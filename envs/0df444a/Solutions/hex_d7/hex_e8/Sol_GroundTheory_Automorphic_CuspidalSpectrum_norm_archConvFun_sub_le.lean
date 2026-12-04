-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.norm_archConvFun_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:03.262386+00:00
-- url     : https://prove2.me/submissions/f59bc1a4-a5bc-461f-b5ca-03cb04b55f37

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
    (hβ0 : ∀ A, 0 ≤ β A) (hβ1 : ∫ A : ArchUnits K n, β A ∂ν = 1) {V : Set (normOneGL K n)}
    (hV : ∀ A : ArchUnits K n, (A : ArchMatrix K n) ∈ tsupport β → archProj K n A ∈ V)
    (g : CompactlySupportedContinuousMap (normOneGL K n) ℂ) {ε : ℝ}
    (hg : ∀ a ∈ V, ∀ x, ‖g (a⁻¹ * x) - g x‖ ≤ ε) (x : normOneGL K n) :
    ‖archConvFun ν β g x - g x‖ ≤ ε := by
  have hint : Integrable (fun A : ArchUnits K n => β A) ν := integrable_bump ν hβ hβc hβu
  have hi1 : Integrable (fun A : ArchUnits K n => (β A : ℂ) * g ((archProj K n A)⁻¹ * x)) ν := by
    obtain ⟨M, hM⟩ := g.continuous.bounded_above_of_compact_support g.hasCompactSupport
    exact (hint.ofReal (𝕜 := ℂ)).mul_bdd
      (g.continuous.comp ((continuous_archProj.inv).mul continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun A => hM _)
  have hi2 : Integrable (fun A : ArchUnits K n => (β A : ℂ) * g x) ν :=
    (hint.ofReal (𝕜 := ℂ)).mul_const _
  have hgx : g x = ∫ A, (β A : ℂ) * g x ∂ν := by
    rw [integral_mul_const, integral_complex_ofReal, hβ1, Complex.ofReal_one, one_mul]
  rw [hgx, archConvFun, ← integral_sub hi1 hi2]
  calc ‖∫ A, ((β A : ℂ) * g ((archProj K n A)⁻¹ * x) - (β A : ℂ) * g x) ∂ν‖
      ≤ ∫ A, β A * ε ∂ν := by
        refine norm_integral_le_of_norm_le (hint.mul_const ε) (Eventually.of_forall fun A => ?_)
        rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 _)]
        by_cases hA : (A : ArchMatrix K n) ∈ tsupport β
        · exact mul_le_mul_of_nonneg_left (hg _ (hV A hA) x) (hβ0 _)
        · rw [image_eq_zero_of_notMem_tsupport hA, zero_mul, zero_mul]
    _ = ε := by rw [integral_mul_const, hβ1, one_mul]
end GroundTheory.Automorphic.CuspidalSpectrum
