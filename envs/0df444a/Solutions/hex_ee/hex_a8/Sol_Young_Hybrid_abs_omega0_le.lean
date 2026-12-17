-- Prove2me | solution 1 for Young.Hybrid.abs_omega0_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:25:22.061393+00:00
-- url     : https://prove2.me/submissions/1367e9f3-395e-46e1-9144-9c0678f02c7c

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# A smooth dyadic partition of unity (blueprint, Prop. 5.5, Step 5)

`ω₀(x) = ρ(x) − ρ(2x)` with `ρ(x) = smoothTransition(2 − x)`, which is `1` for `x ≤ 1` and `0`
for `x ≥ 2`. Then `ω₀` is smooth with `tsupport ω₀ ⊆ [1/2, 2]` (`tsupport_omega0`), and the
dyadic sum telescopes: `∑_{j ≤ J+1} ω₀(2x/2^j) = 1` for `1/2 ≤ x ≤ 2^J` (`sum_omega0_eq_one`).
In `S_∞` it splits `D = m₁ − m₂` and `m₂` into dyadic ranges `V = 2^j/2` (the paper's `1 < V`
misses `D = 1`; starting at `V = 1/2` fixes it).
-/

open Finset
open scoped ContDiff

namespace Young.Hybrid



















end Young.Hybrid



open Finset
open scoped ContDiff
open Young
open Young.Hybrid

theorem solution (x : ℝ) : |omega0 x| ≤ 1 := by
  unfold omega0 rhoCut
  have h1 := Real.smoothTransition.nonneg (2 - x)
  have h2 := Real.smoothTransition.le_one (2 - x)
  have h3 := Real.smoothTransition.nonneg (2 - 2 * x)
  have h4 := Real.smoothTransition.le_one (2 - 2 * x)
  rw [abs_le]; constructor <;> linarith
