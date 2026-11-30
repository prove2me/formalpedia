-- Prove2me | solution 1 for GlobalTheory.TorusFourier.coeff_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T06:19:42.071166+00:00
-- url     : https://prove2.me/submissions/0fa7803d-8120-4d0f-99e1-b801f44d097e

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_2d.hex_b9.Thm_GlobalTheory_TorusFourier_countable_of_isAddFundamentalDomain
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_TorusFourier_coeff_eq_zero_of_period
import Theorems.hex_09.hex_d3.Thm_GlobalTheory_TorusFourier_coeff_one_of_ne_zero
import Theorems.hex_2b.hex_50.Thm_GlobalTheory_TorusFourier_coeff_one_zero
import Theorems.hex_cc.hex_63.Thm_GlobalTheory_TorusFourier_countable_toAddSubgroup
import Theorems.hex_2c.hex_cf.Thm_GlobalTheory_TorusFourier_coeff_partialCoeff_eq_mul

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
open Classical
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x)
    {ν : W₁ →ₗ[ℝ] ℝ} (hν : ∀ l ∈ L₁, ∃ k : ℤ, ν l = k)
    {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ L, ∃ k : ℤ, χ l = k) :
    coeff μ D (partialCoeff μ₁ D₁ j f ν) χ = if χ ∘ₗ j = ν then coeff μ D f χ else 0 := by
  haveI := countable_toAddSubgroup L
  haveI := countable_of_isAddFundamentalDomain hD₁ h0
  rw [coeff_partialCoeff_eq_mul L hD h1 j hc hf ν hχ]
  split_ifs with h
  · rw [h, sub_self, coeff_one_zero h0 h1, one_mul]
  · by_cases hi : ∀ l ∈ L₁, ∃ k : ℤ, χ (j l) = k
    · rw [coeff_one_of_ne_zero hD₁ ?_ (sub_ne_zero.2 (Ne.symm h)), zero_mul]
      intro l hl
      obtain ⟨a, ha⟩ := hν l hl
      obtain ⟨b, hb⟩ := hi l hl
      exact ⟨a - b, by simp [ha, hb]⟩
    · push Not at hi
      obtain ⟨l, hl, hk⟩ := hi
      rw [coeff_eq_zero_of_period (Γ := L.toAddSubgroup) hD hf hχ (hf₁ l hl)
        (fun ⟨k, h⟩ => hk k h), mul_zero]
end GlobalTheory.TorusFourier
