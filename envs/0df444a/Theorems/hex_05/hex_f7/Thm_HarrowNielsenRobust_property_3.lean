-- Prove2me | Theorems.hex_05.hex_f7.Thm_HarrowNielsenRobust_property_3
-- name    : HarrowNielsenRobust.property_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:46.609614+00:00
-- url     : https://prove2.me/theorems/05f7075e-37eb-5304-8598-c48c84d2a254
-- title:
--   Property 3 (Exchange symmetry, p. 10) — $R_r(\mathcal E)=R_r(\mathrm{swap}\circ\mathcal E\circ\mathrm{swap})$
-- statement:
--   For every trace-preserving quantum operation $\mathcal E$ on $A\otimes B$, $R_r(\mathcal E)=R_r(\mathrm{swap}\circ\mathcal E\circ\mathrm{swap})$: the random robustness is not affected if the roles of the systems are interchanged.
--
--   Differences from the source:
--   - reading: "any quantum operation E" in Sec. V → E completely positive and trace-preserving (IsChannel E); reason: Sec. V standing convention "Suppose E and F are trace-preserving quantum operations" (p. 9); R_r(E) = R(E‖D) is defined there for such E
--   - encoding: swap ∘ E ∘ swap (a map on AB when d_A = d_B) → swapConj E, the conjugated map on B ⊗ A, with R_r for the cut B : A; reason: for d_A ≠ d_B the swap maps A⊗B to B⊗A; for d_A = d_B this is the paper's map up to relabelling the cut
--   - encoding: systems A, B of dimensions d_A, d_B ≥ 1 (p. 2) → finite nonempty index types a, b with d_A = card a, d_B = card b; reason: every finite-dimensional system is ℂ^n for a finite basis; nonemptiness is the standing assumption d ≥ 1 (excludes only the degenerate zero-dimensional case)
--   - encoding: robustness = smallest t ≥ 0 (min), +∞ if none (pp. 7, 9) → infimum in ℝ≥0∞ over t : ℝ≥0, ⊤ for the empty set; reason: the separable cone is closed, so the infimum is attained whenever finite; same values
-- source:
--   arXiv:quant-ph/0301108v1, Property 3 (Exchange symmetry, p. 10), p. 10

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Property 3 (exchange symmetry), arXiv:quant-ph/0301108v1, p. 10. `R_r(E) = R_r(swap ∘ E ∘ swap)`:
the random robustness is unchanged when the roles of the systems are interchanged (the right side is
the random robustness of the conjugated map on `B ⊗ A`, for the cut `B : A`). -/
theorem property_3 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) :
    randomRob E = randomRob (swapConj E) := by sorry

end HarrowNielsenRobust
