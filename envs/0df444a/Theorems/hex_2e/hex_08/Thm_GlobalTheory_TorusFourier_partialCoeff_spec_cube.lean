-- Prove2me | Theorems.hex_2e.hex_08.Thm_GlobalTheory_TorusFourier_partialCoeff_spec_cube
-- name    : GlobalTheory.TorusFourier.partialCoeff_spec_cube
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:30.924906+00:00
-- url     : https://prove2.me/theorems/2e08e3bb-6ed3-5cb1-9875-4c3ce61f54f4
-- title:
--   Torus Fourier: partial Coeff spec cube
-- statement:
--   The Torus Fourier construction uses the partial Coeff spec cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L443-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L443-L473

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
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]
open Classical

theorem GlobalTheory.TorusFourier.partialCoeff_spec_cube {ι : Type*} [Fintype ι] (ω : Basis ι ℝ W)
    {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ i x, f (x + ω i) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x) :
    (∀ ν : W₁ →ₗ[ℝ] ℝ, (∀ l ∈ L₁, ∃ k : ℤ, ν l = k) →
      Continuous (partialCoeff μ₁ D₁ j f ν) ∧
      (∀ i b, partialCoeff μ₁ D₁ j f ν (b + ω i) = partialCoeff μ₁ D₁ j f ν b) ∧
      (∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) →
        cubeCoeff ω (partialCoeff μ₁ D₁ j f ν) χ = if χ ∘ₗ j = ν then cubeCoeff ω f χ else 0) ∧
      (partialCoeff μ₁ D₁ j f ν = 0 ↔
        ∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → χ ∘ₗ j = ν → cubeCoeff ω f χ = 0)) ∧
    (∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → (¬ ∀ l ∈ L₁, ∃ k : ℤ, χ (j l) = k) →
      cubeCoeff ω f χ = 0) ∧
    (f = 0 ↔ ∀ χ : W →ₗ[ℝ] ℝ, (∀ i, ∃ k : ℤ, χ (ω i) = k) → cubeCoeff ω f χ = 0) := by sorry
