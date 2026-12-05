/-
  Running Average Proof
  =====================
  Prove that the incremental running average formula:

      avg' = (avg * n + x) / (n + 1)

  produces the same result as the batch average (sum / count)
  when computed over the rationals ℚ.
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.List.Defs
public import Mathlib.Tactic

@[expose] public section

/-- One step of the running average update. -/
def runningStep (avg : ℚ) (n : ℕ) (x : ℚ) : ℚ :=
  (avg * n + x) / (n + 1)

/-- Key lemma: if avg = sum / n, then runningStep avg n x = (sum + x) / (n + 1). -/
lemma runningStep_eq (avg sum : ℚ) (n : ℕ) (x : ℚ)
    (hn : (n : ℚ) ≠ 0) (h : avg = sum / n) :
    runningStep avg n x = (sum + x) / (n + 1) := by
  unfold runningStep
  rw [h]
  field_simp [hn]

/-- For n = 0, the first element is its own average: x / 1. -/
lemma runningStep_zero (x : ℚ) :
    runningStep 0 0 x = x := by
  simp [runningStep]

/-- The running average of a list, computed by folding runningStep. -/
def runAvgFold : List ℚ → ℚ × ℕ
  | [] => (0, 0)
  | x :: xs => xs.foldl (fun (p : ℚ × ℕ) y => (runningStep p.1 p.2 y, p.2 + 1)) (x, 1)

/-- The sum of a list. -/
def listSum : List ℚ → ℚ
  | [] => 0
  | x :: xs => x + listSum xs

/-- The fold preserves the invariant `average * count = sum`, adding
    the sum of the remaining elements to the initial sum. -/
theorem fold_invariant (xs : List ℚ) (avg₀ : ℚ) (n₀ : ℕ) (s₀ : ℚ)
    (hn₀ : 0 < n₀) (hinv : avg₀ * n₀ = s₀) :
    let res := xs.foldl (fun (p : ℚ × ℕ) y => (runningStep p.1 p.2 y, p.2 + 1)) (avg₀, n₀)
    res.1 * res.2 = s₀ + listSum xs := by
  induction xs generalizing avg₀ n₀ s₀ with
  | nil =>
    simpa only [List.foldl_nil, listSum, add_zero] using hinv
  | cons x xs ih =>
    have hstep : runningStep avg₀ n₀ x * (n₀ + 1 : ℕ) = s₀ + x := by
      have hden : (n₀ : ℚ) + 1 ≠ 0 := by positivity
      simp only [runningStep, Nat.cast_add, Nat.cast_one]
      field_simp [hden]
      linarith [hinv]
    simp only [List.foldl_cons, listSum]
    calc
      _ = (s₀ + x) + listSum xs :=
        ih (runningStep avg₀ n₀ x) (n₀ + 1) (s₀ + x) (by omega) hstep
      _ = s₀ + (x + listSum xs) := by ring

/-- Each fold step increments the count, regardless of the current average. -/
lemma fold_count (xs : List ℚ) (avg₀ : ℚ) (n₀ : ℕ) :
    (xs.foldl (fun (p : ℚ × ℕ) y => (runningStep p.1 p.2 y, p.2 + 1))
      (avg₀, n₀)).2 = n₀ + xs.length := by
  induction xs generalizing avg₀ n₀ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih]
    omega

/-- For a nonempty list, the final average times its count equals its sum. -/
theorem running_avg_correct (x : ℚ) (xs : List ℚ) :
    let res := runAvgFold (x :: xs)
    res.1 * res.2 = listSum (x :: xs) := by
  simpa only [runAvgFold, listSum] using
    fold_invariant xs x 1 x (by omega) (by simp)

/-- Therefore: res.1 = listSum / length, the batch average. -/
theorem running_eq_batch_avg (x : ℚ) (xs : List ℚ) :
    (runAvgFold (x :: xs)).1 = listSum (x :: xs) / (xs.length + 1) := by
  have key := running_avg_correct x xs
  have hlen : (runAvgFold (x :: xs)).2 = xs.length + 1 := by
    simpa only [runAvgFold, Nat.add_comm] using fold_count xs x 1
  have hden : (xs.length : ℚ) + 1 ≠ 0 := by positivity
  dsimp only at key
  rw [hlen, Nat.cast_add, Nat.cast_one] at key
  apply (eq_div_iff hden).2
  exact key
