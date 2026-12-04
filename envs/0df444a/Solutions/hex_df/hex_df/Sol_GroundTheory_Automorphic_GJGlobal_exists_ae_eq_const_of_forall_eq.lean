-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.exists_ae_eq_const_of_forall_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:14:52.191133+00:00
-- url     : https://prove2.me/submissions/45f6f4e4-2e12-47fc-b7e2-09c82435d991

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_cf.hex_a2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMean
import Theorems.hex_7a.hex_65.Thm_GroundTheory_Automorphic_RightCosetSpace_coeFn_rightRegularRep
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing InnerProductSpace ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.GJGlobal
private theorem _root_.p2mImportedProof {c : Lp ℂ 2 (quotientMeasure Γ₁ μ)}
    (hc : ∀ g, rightRegularRep Γ₁ μ g c = c) :
    ∃ κ : ℂ, (c : RightCosetSpace Γ₁ → ℂ) =ᵐ[quotientMeasure Γ₁ μ] fun _ => κ := by
  set C : normOneGL K n → ℂ := fun x => c (mk Γ₁ x) with hCdef
  have hCm : StronglyMeasurable C := stronglyMeasurable_lift Γ₁ μ c
  have h1 : ∀ g : normOneGL K n, ∀ᵐ x ∂μ, C (x * g) = C x := by
    intro g
    have h := coeFn_rightRegularRep Γ₁ μ g c
    rw [hc g] at h
    have h2 := (quasiMeasurePreserving_mk Γ₁ μ).ae h
    filter_upwards [h2] with x hx
    rw [rightMul_mk] at hx
    exact hx.symm
  have hset : MeasurableSet {p : normOneGL K n × normOneGL K n | C (p.1 * p.2) = C p.1} :=
    measurableSet_eq_fun (hCm.measurable.comp continuous_mul.measurable)
      (hCm.measurable.comp measurable_fst)
  have h2 : ∀ᵐ x ∂μ, ∀ᵐ g ∂μ, C (x * g) = C x :=
    (Measure.ae_ae_comm hset).2 (ae_of_all _ h1)
  have : (ae μ).NeBot := ae_neBot.2 (NeZero.ne μ)
  obtain ⟨x₀, hx₀⟩ := h2.exists
  refine ⟨C x₀, ?_⟩
  have h3 : ∀ᵐ y ∂μ, C y = C x₀ := by
    have h4 : μ {y | ¬ C y = C x₀} = 0 := by
      rw [← measure_preimage_mul μ x₀]
      exact ae_iff.1 hx₀
    exact ae_iff.2 h4
  have hmeas : MeasurableSet {q : RightCosetSpace Γ₁ | c q = C x₀} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable c).measurable measurable_const
  change ∀ᵐ q ∂(Measure.map (mk Γ₁) (μ.restrict (fundamentalDomain Γ₁))), c q = C x₀
  rw [ae_map_iff (measurable_mk Γ₁).aemeasurable hmeas]
  exact ae_restrict_of_ae h3
end GroundTheory.Automorphic.GJGlobal

private abbrev p2mImportedClaim.{p2mUniv0} : Prop := type_of% @p2mImportedProof.{p2mUniv0}
theorem _root_.solution.{p2mUniv0} : p2mImportedClaim.{p2mUniv0} := @p2mImportedProof.{p2mUniv0}
