-- Prove2me | Theorems.hex_3d.hex_4a.Thm_HarrowNielsenRobust_property_1
-- name    : HarrowNielsenRobust.property_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:28.542483+00:00
-- url     : https://prove2.me/theorems/3d4aed03-8ae2-548d-b9ff-11be4ff699e8
-- title:
--   Property 1 (Non-negativity and locality, p. 10) — $R_r(\mathcal E)\ge0$, with equality iff $\mathcal E$ is separable
-- statement:
--   For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$, $R_r(\mathcal E)\ge0$, with equality if and only if $\mathcal E$ is a separable quantum operation.
--
--   Differences from the source:
--   - reading: "any quantum operation E" in Sec. V → E completely positive and trace-preserving (IsChannel E); reason: Sec. V standing convention "Suppose E and F are trace-preserving quantum operations" (p. 9); R_r(E) = R(E‖D) is defined there for such E
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 1 (Non-negativity and locality, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 1 (non-negativity and locality), arXiv:quant-ph/0301108v1, p. 10. For a
trace-preserving quantum operation `E`, `R_r(E) ≥ 0`, with equality if and only if `E` is a separable
quantum operation. -/
theorem property_1 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) :
    0 ≤ randomRob E ∧ (randomRob E = 0 ↔ IsSeparableOp E) := by sorry

end HarrowNielsenRobust
