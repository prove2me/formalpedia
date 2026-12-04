-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.inner_map_expG_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:53.671863+00:00
-- url     : https://prove2.me/submissions/d6c35ddc-add7-4e8d-8095-a581101b5bcb

import Mathlib
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_25.hex_6e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Density
import Definitions.hex_df.hex_d0.Def_GroundTheory_AutomorphicForms_L2LocalComponents_Analytic
import Theorems.hex_af.hex_4b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coeffLin_apply
import Theorems.hex_16.hex_f3.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_analyticAt_coeff
import Theorems.hex_d0.hex_a1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_eq_zero_of_iteratedDeriv_eq_zero
import Theorems.hex_80.hex_59.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_iteratedDeriv_coeff_line
import Theorems.hex_47.hex_04.Thm_GroundTheory_Automorphic_ArchWhittaker_coe_compr_apply
import Theorems.hex_a6.hex_a0.Thm_GroundTheory_Automorphic_ArchWhittaker_wProjL_apply
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_ec.hex_67.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_smoothMap
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_53.hex_53.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_expG_add_smul
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_ba.hex_ac.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_sub
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_5c.hex_13.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_sub
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_5a.hex_e9.Thm_GroundTheory_Automorphic_Sobolev_OpBound_sub
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.coe_compr_apply
attribute [local simp] GroundTheory.Automorphic.ArchWhittaker.wProjL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_smoothMap
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coeffLin_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Filter Topology Polynomial
open scoped ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {ι : Type*} [Fintype ι] (bL : Module.Basis ι ℝ h.lieSubalgebra)
    (S : Submodule ℂ E) (hS : ∀ v ∈ S, h.IsSmoothVector π v)
    (hSd : ∀ X : 𝔤, ∀ v ∈ S, h.derivOp π X v ∈ S)
    (hSP : ∀ v (hv : v ∈ S), ∃ P : ℂ[X], P.Monic ∧
      aeval (h.uAction π (h.laplacianElt bL)) P ⟨v, hS v hv⟩ = 0)
    {w : E} (hw : ∀ v ∈ S, ⟪w, v⟫_ℂ = 0) {v : E} (hv : v ∈ S) (Y : 𝔤) :
    ⟪w, π (h.expG Y) v⟫_ℂ = 0 := by
  set ℓ : E →L[ℂ] ℂ := innerSL ℂ w
  have hℓ : ∀ x, ℓ x = ⟪w, x⟫_ℂ := fun x => rfl
  obtain ⟨P, hP, hPv⟩ := hSP v hv
  set f : ℝ → ℂ := fun t => ℓ (π (h.expG (t • Y)) v) with hf

  have han : AnalyticOnNhd ℝ f Set.univ := by
    intro t₀ _
    have h1 := h.analyticAt_coeff π bL hP hPv ℓ (h.expG (t₀ • Y))
    have h2 : AnalyticAt ℝ (fun t : ℝ => (t - t₀) • Y) t₀ :=
      (analyticAt_id.sub analyticAt_const).smul analyticAt_const
    have h3 : AnalyticAt ℝ ((fun Z : 𝔤 => ℓ (π (h.expG (t₀ • Y) * h.expG Z) v)) ∘
        (fun t : ℝ => (t - t₀) • Y)) t₀ := by
      refine AnalyticAt.comp ?_ h2
      simpa using h1
    refine h3.congr (Eventually.of_forall fun t => ?_)
    simp only [Function.comp_apply, hf]
    rw [← h.expG_add_smul, add_sub_cancel]

  have hder : ∀ k, iteratedDeriv k f 0 = 0 := by
    intro k
    rw [hf, h.iteratedDeriv_coeff_line π (hS v hv) ℓ Y k]
    simp only [zero_smul, h.expG_zero, BanachRep.map_one, one_apply_eq_self]
    rw [hℓ]
    refine hw _ ?_
    clear hf han
    induction k with
    | zero => exact hv
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hSd Y _ ih
  have := eq_zero_of_iteratedDeriv_eq_zero han hder 1
  simp only [hf, one_smul] at this
  rw [hℓ] at this
  exact this
end GroundTheory.Automorphic.IsExpLieAlgebra
