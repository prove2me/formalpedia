-- Prove2me | Theorems.hex_20.hex_d2.Thm_hasDerivAt_picardSol
-- name    : hasDerivAt_picardSol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:52:41.89538+00:00
-- url     : https://prove2.me/theorems/20d29fc9-5506-5af3-a501-34c85f4b415e
-- title:
--   has Deriv At picard Sol: has Deriv At picard Sol
-- statement:
--   **Existence.** The Picard series solves `W' = C W`, `W(0) = 1`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L576-L582
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L576-L582

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]

theorem hasDerivAt_picardSol {C : ℝ → 𝔸} (hC : Continuous C) {M : ℝ} (hM : ∀ t, ‖C t‖ ≤ M)
    (t : ℝ) : HasDerivAt (picardSol C) (C t * picardSol C t) t := by sorry
