-- Prove2me | Theorems.hex_09.hex_d3.Thm_GlobalTheory_TorusFourier_coeff_one_of_ne_zero
-- name    : GlobalTheory.TorusFourier.coeff_one_of_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:04:31.02307+00:00
-- url     : https://prove2.me/theorems/09d3a86c-641e-41e3-aad5-3b21e6d332c3
-- title:
--   Torus Fourier: coeff one of ne zero
-- statement:
--   The Torus Fourier construction uses the coeff one of ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L175-L180

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]

theorem GlobalTheory.TorusFourier.coeff_one_of_ne_zero {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k)
    (h0 : χ ≠ 0) : coeff μ D (fun _ => 1) χ = 0 := by sorry
