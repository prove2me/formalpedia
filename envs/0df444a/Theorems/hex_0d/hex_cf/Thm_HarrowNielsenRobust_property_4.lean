-- Prove2me | Theorems.hex_0d.hex_cf.Thm_HarrowNielsenRobust_property_4
-- name    : HarrowNielsenRobust.property_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:46.613347+00:00
-- url     : https://prove2.me/theorems/0dcfd13a-b740-50a3-a611-87b1b97469da
-- title:
--   Property 4 (Time-reversal invariance, p. 10) — $R_r(U)=R_r(U^\dagger)$
-- statement:
--   For every unitary $U$ on $A\otimes B$, $R_r(U)=R_r(U^\dagger)$.
--
--   Differences from the source:
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 4 (Time-reversal invariance, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 4 (time-reversal invariance), arXiv:quant-ph/0301108v1, p. 10. For a unitary `U`,
`R_r(U) = R_r(U†)`. -/
theorem property_4 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (U : Matrix (a × b) (a × b) ℂ) (hU : U ∈ Matrix.unitaryGroup (a × b) ℂ) :
    randomRob (adU U) = randomRob (adU Uᴴ) := by sorry

end HarrowNielsenRobust
