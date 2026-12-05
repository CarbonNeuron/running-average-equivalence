# Running Average Equivalence

A Lean 4 proof that the incremental running average equals the batch average
for every nonempty list of rational numbers, using Mathlib.

## The theorem

Given an average `avg` of `n` elements and a new element `x`, update the average by

```text
avg' = (avg * n + x) / (n + 1)
```

Start with the first element as the average and a count of one, then fold this
update over the remaining elements. The result is exactly

```text
batch average = sum of all elements / number of elements
```

The main theorem in [RunningAvg.lean](RunningAvg.lean) states:

```lean
theorem running_eq_batch_avg (x : ℚ) (xs : List ℚ) :
    (runAvgFold (x :: xs)).1 = listSum (x :: xs) / (xs.length + 1)
```

Writing the list as `x :: xs` guarantees that it is nonempty and its denominator
is positive. `runAvgFold` returns the final average and count as a pair.

## How the proof works

The fold maintains the invariant

```text
average * count = sum of the elements processed so far
```

The first element satisfies it because `x * 1 = x`. For each update,
multiplying the new average by its new count cancels the nonzero denominator:

```text
avg' * (n + 1) = avg * n + x = previous sum + x
```

Induction over the remaining list proves this invariant (`fold_invariant`).
A separate induction proves that every step increments the count (`fold_count`).
Combining the two gives the final average times the list length equal to the
list sum; dividing by the positive length proves `running_eq_batch_avg`.

The algebra uses Mathlib's `field_simp`, `ring`, and `linarith` tactics, with
`omega` for natural-number arithmetic and `positivity` for nonzero denominators.
The proof contains no `sorry` or added axioms.

## Build

Install Lean's [elan toolchain manager](https://leanprover-community.github.io/get_started.html),
which provides `lean` and `lake`, then run:

```sh
git clone https://github.com/CarbonNeuron/running-average-equivalence.git
cd running-average-equivalence
lake exe cache get
lake build
```

`lean-toolchain` pins Lean to `v4.36.0`, and `lake-manifest.json` pins the
dependencies, including Mathlib. `lake exe cache get` downloads Mathlib's
precompiled artifacts to avoid compiling the dependency from scratch.
`lake build` checks the proof.

## Floating-point caveat

This theorem uses exact arithmetic over `ℚ`. Floating-point implementations
round intermediate operations, so the incremental and batch averages can
diverge numerically. The theorem does not establish bit-for-bit equality or
error bounds for floating-point arithmetic.

## License

[MIT](LICENSE).
