-- Prove2me | solution 2 for GroundTheory.Automorphic.MultiplicityOne.eq_zero_of_forall_whittakerOne_rconv_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:52:47.622484+00:00
-- url     : https://prove2.me/submissions/8b63cc85-86c6-4c62-a9f5-c97fdba4097e

import Mathlib
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Theorems.hex_78.hex_05.Thm_GroundTheory_Automorphic_MultiplicityOne_rconv_eq_zero_of_whittakerOne
import Theorems.hex_39.hex_ef.Thm_GroundTheory_Automorphic_MultiplicityOne_exists_isSmoothTest_near
import Theorems.hex_32.hex_de.Thm_GroundTheory_Automorphic_UnitaryRep_integrated_eq_zero_of_dense
import Theorems.hex_13.hex_c9.Thm_GroundTheory_Automorphic_UnitaryRep_exists_integrated_ne_zero
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_46.hex_51.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_ae_eq_rconvQ
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective

/- Private copy of GroundTheory.Automorphic.MultiplicityOne.integrated_eq_zero_of_rconv_eq_zero with its own proof. -/
section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk



set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.MultiplicityOne
private theorem _root_.GroundTheory.Automorphic.MultiplicityOne.integrated_eq_zero_of_rconv_eq_zero {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)}
    {f : CompactlySupportedContinuousMap (normOneGL K n) ℂ} (h : ∀ x, rconv Γ₁ μ f φ x = 0) :
    (rightRegularRep Γ₁ μ).integrated μ (UnitaryRep.ccToL1 μ f) φ = 0 := by
  have := isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [integrated_ae_eq_rconvQ Γ₁ μ f φ] with q hq
  rw [hq]
  obtain ⟨x, rfl⟩ := mk_surjective Γ₁ q
  rw [rconvQ_mk, h x]
  rfl
end GroundTheory.Automorphic.MultiplicityOne
end
end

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
open GroundTheory.Automorphic.MultiplicityOne
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)}
    (hφ : φ ∈ cuspidalL2 μ)
    (h : ∀ f, IsSmoothTest f → ∀ x, whittakerOne (rconv Γ₁ μ f φ) x = 0) : φ = 0 := by
  by_contra hne
  obtain ⟨g, hg⟩ := UnitaryRep.exists_integrated_ne_zero (rightRegularRep Γ₁ μ) μ hne
  exact hg (UnitaryRep.integrated_eq_zero_of_dense (rightRegularRep Γ₁ μ) μ IsSmoothTest
    (fun g ε hε => exists_isSmoothTest_near μ g hε) (fun f hf =>
      integrated_eq_zero_of_rconv_eq_zero μ (rconv_eq_zero_of_whittakerOne μ hφ hf (h f hf))) g)
end GroundTheory.Automorphic.MultiplicityOne
