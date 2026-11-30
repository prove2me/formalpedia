-- Prove2me | Theorems.hex_0f.hex_b2.Thm_GlobalTheory_TorusFourier_eq_zero_iff
-- name    : GlobalTheory.TorusFourier.eq_zero_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:28.969182+00:00
-- url     : https://prove2.me/theorems/0fb2f583-4b59-5e92-85dc-547fe5b0ce19
-- title:
--   Torus Fourier: eq zero iff
-- statement:
--   The Torus Fourier construction uses the eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L261-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L261-L293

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

theorem GlobalTheory.TorusFourier.eq_zero_iff (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] {D : Set W}
    (hD : IsAddFundamentalDomain L D μ) {f : W → ℂ} (hc : Continuous f)
    (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x) :
    f = 0 ↔ ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → coeff μ D f χ = 0 := by sorry
