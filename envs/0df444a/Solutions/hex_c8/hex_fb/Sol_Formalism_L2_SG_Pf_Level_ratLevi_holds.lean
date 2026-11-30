-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Level.ratLevi_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:53:40.478137+00:00
-- url     : https://prove2.me/submissions/f372afef-5558-4ecf-ab57-a5fa2e0cef18

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Theorems.hex_af.hex_67.Thm_Formalism_L2_SG_Pf_Level_HGL_coe
import Theorems.hex_64.hex_53.Thm_Formalism_L2_SG_Pf_Level_HGL_mem
import Theorems.hex_cd.hex_51.Thm_Formalism_L2_SG_Pf_Level_Hm_e
import Theorems.hex_6c.hex_48.Thm_Formalism_L2_SG_Pf_Level_Hm_f
import Theorems.hex_44.hex_dc.Thm_Formalism_L2_SG_Pf_Level_levi_fixes_z
import Theorems.hex_50.hex_f8.Thm_Formalism_L2_SG_Pf_Level_SRat_nrat
import Theorems.hex_54.hex_b8.Thm_Formalism_L2_SG_Pf_Level_transfer_span
import Theorems.hex_31.hex_75.Thm_Formalism_L2_SG_Pf_Level_transfer3
import Theorems.hex_e6.hex_a1.Thm_Formalism_L2_SG_Pf_Level_ratGA_mem
import Theorems.hex_c0.hex_20.Thm_Formalism_L2_SG_Pf_Level_uMat_ratGA_inv
import Theorems.hex_d2.hex_ca.Thm_Formalism_L2_SG_Pf_Level_fmat_ratGA_inv
import Theorems.hex_c4.hex_69.Thm_Formalism_L2_SG_Pf_Level_descend
import Theorems.hex_7f.hex_eb.Thm_Formalism_L2_SG_Pf_Level_descend_range
import Theorems.hex_9f.hex_1c.Thm_Formalism_L2_SG_Pf_Level_incl_sub_mulVec
import Theorems.hex_14.hex_61.Thm_Formalism_L2_SG_Pf_Level_rvHom_apply
import Theorems.hex_f0.hex_7c.Thm_Formalism_L2_SG_Pf_Level_rv_smul
import Theorems.hex_25.hex_89.Thm_Formalism_L2_SG_Pf_Level_rv_span
import Theorems.hex_a5.hex_89.Thm_Formalism_L2_SG_Pf_Level_incl_span
import Theorems.hex_b2.hex_85.Thm_Formalism_L2_SG_Pf_Level_image_lt_r
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_fc.hex_09.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_incl
import Theorems.hex_e7.hex_b7.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_incl
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.Level
theorem _root_.solution : RatLevi X u := by
  intro γ hγ hγI hγf
  obtain ⟨γ₀, hγU, hinf, hfin⟩ := id hγ
  have hS : SRat (X := X) (u := u) (γ₀ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
      ((γ₀⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) := by
    refine ⟨hγU, by simp, by simp, fun a => ?_, ?_⟩
    · have h1 := hγf.1 a
      rw [hfin, incl_sub_mulVec] at h1
      exact descend X _ _ h1
    · have h1 := hγf.2
      rw [hfin, incl_sub_mulVec] at h1
      rw [← spL_range]
      exact descend_range X _ h1
  have hHU := HGL_mem hS
  have hN := hS.nrat
  set H := HGL hS with hHdef
  set G := (γ₀ : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
  set Hi := ((H⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E)
  have hHm : (H : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = Hm (X := X) (u := u) G := HGL_coe hS
  refine ⟨γ * (ratGA X H hHU)⁻¹, ratGA X H hHU, by group,
    mul_mem hγ (inv_mem (ratGA_mem X H hHU)), fun v => ?_, ?_, ?_⟩
  · have hM : uMat ((γ * (ratGA X H hHU)⁻¹).1 v) = (X.B.I.P v)⁻¹ * (G * Hi).map (X.B.I.φ v) * X.B.I.P v := by
      have e : uMat ((γ * (ratGA X H hHU)⁻¹).1 v) = uMat (γ.1 v) * uMat ((ratGA X H hHU)⁻¹.1 v) := rfl
      rw [e, hinf v, uMat_ratGA_inv, Matrix.map_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X.B.I.P v) (X.B.I.P v)⁻¹, Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv, Matrix.one_mul]
    have hrv : ∀ x, (uMat ((γ * (ratGA X H hHU)⁻¹).1 v) - 1) *ᵥ rvHom X v x = rvHom X v ((G * Hi - 1) *ᵥ x) := by
      intro x
      rw [hM, sub_mulVec, one_mulVec, rvHom_apply, rvHom_apply, rv_mulVec, sub_mulVec, one_mulVec]
      exact ((rvHom X v).map_sub _ _).symm
    refine ⟨⟨fun a => ?_, ?_⟩, fun y hy => ?_⟩
    · have := hrv (X.eR a)
      rw [rvHom_apply] at this
      rw [this]
      exact transfer_span (X.B.I.φ v) (rvHom X v) (rv_smul X v) _ _ (hN.n1 a)
    · have := hrv (X.zR u)
      rw [rvHom_apply] at this
      rw [this]
      have h2 := hN.n2
      rw [← image_lt_r] at h2
      exact transfer_span (X.B.I.φ v) (rvHom X v) (rv_smul X v) _ _ h2
    · have h3 := transfer3 (X.B.I.φ v) (rvHom X v) (rv_smul X v) (hJ (X.B.I.ε v))
        (fun x y y' => by simp [hJ, mulVec_add, dotProduct_add])
        (fun x c y => by simp [hJ, mulVec_smul, dotProduct_smul])
        (fun x y => hJ_rv X v x y) (rv_span X v) hN (uMat ((γ * (ratGA X H hHU)⁻¹).1 v))
        (fun x => by rw [hM, rvHom_apply, rvHom_apply, rv_mulVec]) y hy
      show _ ∈ spanLt _ _
      unfold spanLt
      rw [image_lt_r]
      exact h3
  · have hF : X.B.I.fmat ((γ * (ratGA X H hHU)⁻¹).2) = (G * Hi).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) := by
      rw [Prod.snd_mul, fmat_mul, hfin, fmat_ratGA_inv, Matrix.map_mul]
    refine ⟨fun a => ?_, ?_, fun y hy => ?_⟩
    · rw [hF, incl_sub_mulVec]
      exact transfer_span (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) (inclHom X) (fun c x => incl_smul X c x) _ _
        (hN.n1 a)
    · rw [hF, incl_sub_mulVec]
      have h2 := hN.n2
      rw [← Set.image_univ] at h2 ⊢
      exact transfer_span (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) (inclHom X) (fun c x => incl_smul X c x) _ _ h2
    · rw [hF]
      exact transfer3 (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) (inclHom X) (fun c x => incl_smul X c x) (hA X.B.I)
        (fun x y y' => unitaryCongruence.hA_add_right X.B.I _ y y') (fun x c y => unitaryCongruence.hA_smul_right X.B.I _ y c)
        (fun x y => hA_incl X x y) (incl_span X) hN _ (fun x => incl_mulVec X _ x) y hy
  · refine Subgroup.mem_inf.2 ⟨ratGA_mem X H hHU, Subgroup.mem_prod.2 ⟨fun v x hx => ?_, fun x hx => ?_⟩⟩
    · have hfix : (H : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ x = x := by
        rw [hHm]
        rcases hx with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hz
        · exact Hm_e a
        · exact Hm_f a
        · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact levi_fixes_z
      show ((X.B.I.P v)⁻¹ * (H : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v) *ᵥ
        rv X.B.I v x = rv X.B.I v x
      rw [rv_mulVec, hfix]
    · have hfix : (H : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ x = x := by
        rw [hHm]
        rcases hx with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hz
        · exact Hm_e a
        · exact Hm_f a
        · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact levi_fixes_z
      show (H : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ
        incl X.B.I x = incl X.B.I x
      rw [incl_mulVec, hfix]
end Formalism.L2.SG.Pf.Level
