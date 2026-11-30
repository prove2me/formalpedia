-- Prove2me | Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorusFourier_integral_span_iff
-- name    : GlobalTheory.TorusFourier.integral_span_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:29.556218+00:00
-- url     : https://prove2.me/theorems/33e43862-2d72-5851-ad8f-2ee269e4e8dd
-- title:
--   Torus Fourier: integral span iff
-- statement:
--   The Torus Fourier construction uses the integral span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L89-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L89-L100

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
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]

theorem GlobalTheory.TorusFourier.integral_span_iff {ι : Type*} (ω : ι → W) (χ : W →ₗ[ℝ] ℝ) :
    (∀ l ∈ Submodule.span ℤ (Set.range ω), ∃ k : ℤ, χ l = k) ↔ ∀ i, ∃ k : ℤ, χ (ω i) = k := by sorry
