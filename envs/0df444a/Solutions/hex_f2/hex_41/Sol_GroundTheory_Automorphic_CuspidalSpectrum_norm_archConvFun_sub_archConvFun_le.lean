-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_archConvFun_sub_archConvFun_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:02.211515+00:00
-- url     : https://prove2.me/submissions/98061e07-fafd-432e-8a6f-71b0d9c55ad0

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Theorems.hex_63.hex_e2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_integrable_bump
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure]
variable {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution (hβ : Continuous β) (hβc : HasCompactSupport β)
    (hβu : tsupport β ⊆ range (Units.val : ArchUnits K n → ArchMatrix K n))
    (hβ0 : ∀ A, 0 ≤ β A) (hβ1 : ∫ A : ArchUnits K n, β A ∂ν = 1)
    (g h : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {B : ℝ}
    (hB : ∀ y, ‖h y - g y‖ ≤ B) (x : normOneGL K n) :
    ‖archConvFun ν β h x - archConvFun ν β g x‖ ≤ B := by
  have hint : Integrable (fun A : ArchUnits K n => β A) ν := integrable_bump ν hβ hβc hβu
  have hi : ∀ g' : CompactlySupportedContinuousMap (normOneGL K n) ℂ,
      Integrable (fun A : ArchUnits K n => (β A : ℂ) * g' ((archProj K n A)⁻¹ * x)) ν := by
    intro g'
    obtain ⟨M, hM⟩ := g'.continuous.bounded_above_of_compact_support g'.hasCompactSupport
    exact (hint.ofReal (𝕜 := ℂ)).mul_bdd
      (g'.continuous.comp ((continuous_archProj.inv).mul continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun A => hM _)
  rw [archConvFun, archConvFun, ← integral_sub (hi h) (hi g)]
  calc ‖∫ A, ((β A : ℂ) * h ((archProj K n A)⁻¹ * x) - (β A : ℂ) * g ((archProj K n A)⁻¹ * x)) ∂ν‖
      ≤ ∫ A, β A * B ∂ν := by
        refine norm_integral_le_of_norm_le (hint.mul_const B) (Eventually.of_forall fun A => ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 _)]
        exact mul_le_mul_of_nonneg_left (hB _) (hβ0 _)
    _ = B := by rw [integral_mul_const, hβ1, one_mul]
end GroundTheory.Automorphic.CuspidalSpectrum
