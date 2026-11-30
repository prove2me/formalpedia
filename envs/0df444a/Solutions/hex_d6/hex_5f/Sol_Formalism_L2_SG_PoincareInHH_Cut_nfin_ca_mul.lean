-- Prove2me | solution 1 for Formalism.L2.SG.PoincareInHH.Cut.nfin_ca_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:09:30.224429+00:00
-- url     : https://prove2.me/submissions/d71eb41e-86de-4bdc-8f8e-b0dcd73010c5

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Theorems.hex_9b.hex_8a.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_f_e
import Theorems.hex_bb.hex_98.Thm_Formalism_L2_SG_PoincareInHH_Cut_adelicHermitian_hyperbolicF_anisotropic_eq_zero
import Theorems.hex_09.hex_f4.Thm_Formalism_L2_SG_PoincareInHH_Cut_hAlin_apply
import Theorems.hex_c2.hex_14.Thm_Formalism_L2_SG_PoincareInHH_Cut_usp_range
import Theorems.hex_41.hex_25.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_f_usp
import Theorems.hex_44.hex_d6.Thm_Formalism_L2_SG_PoincareInHH_Cut_nfin_sub_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
variable {X u}
namespace Formalism.L2.SG.PoincareInHH.Cut
theorem _root_.solution {n n' : X.B.I.Gf} (hn : n ∈ X.NfinU u) (hn' : n' ∈ X.NfinU u) (a : Fin D.R.rS) :
    hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat (n * n') *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) =
      hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) +
        hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n' *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) := by
  have hadd : ∀ p q : VA X.B.I, hA X.B.I (incl X.B.I (X.fR a)) (p + q) = hA X.B.I (incl X.B.I (X.fR a)) p + hA X.B.I (incl X.B.I (X.fR a)) q :=
    fun p q => by simpa only [hAlin_apply] using (hAlin X (incl X.B.I (X.fR a))).map_add p q
  have hsub : ∀ p q : VA X.B.I, hA X.B.I (incl X.B.I (X.fR a)) (p - q) = hA X.B.I (incl X.B.I (X.fR a)) p - hA X.B.I (incl X.B.I (X.fR a)) q :=
    fun p q => by simpa only [hAlin_apply] using (hAlin X (incl X.B.I (X.fR a))).map_sub p q
  have hw : (X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a) ∈ Usp X (a.1 + 1) := by
    unfold Formalism.L2.SG.HidaSetting.nxt
    split_ifs with h
    · exact hn'.1 ⟨a.1 + 1, h⟩
    · have hr : a.1 + 1 = D.R.rS := by have := a.2; omega
      rw [hr, ← usp_range]
      exact hn'.2.1
  have hv0 : hA X.B.I (incl X.B.I (X.fR a)) (incl X.B.I (nxt X.eR (X.zR u) a)) = 0 := by
    unfold Formalism.L2.SG.HidaSetting.nxt
    split_ifs with h
    · rw [hA_f_e, if_neg]
      intro h'
      have := congrArg Fin.val h'
      simp at this
    · exact adelicHermitian_hyperbolicF_anisotropic_eq_zero X u a
  have hfix : hA X.B.I (incl X.B.I (X.fR a)) (X.B.I.fmat n *ᵥ ((X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a))) =
      hA X.B.I (incl X.B.I (X.fR a)) ((X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) := by
    have e1 : X.B.I.fmat n *ᵥ ((X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) =
        (X.B.I.fmat n - 1) *ᵥ ((X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) + (X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a) := by
      rw [sub_mulVec (X.B.I.fmat n), one_mulVec, sub_add_cancel]
    rw [e1, hadd, hA_f_usp X a _ (by simpa using nfin_sub_le hn (a.1 + 1) _ hw), zero_add]
  have e2 : X.B.I.fmat (n * n') *ᵥ incl X.B.I (nxt X.eR (X.zR u) a) = X.B.I.fmat n *ᵥ incl X.B.I (nxt X.eR (X.zR u) a) + X.B.I.fmat n *ᵥ ((X.B.I.fmat n' - 1) *ᵥ incl X.B.I (nxt X.eR (X.zR u) a)) := by
    rw [fmat_mul, ← mulVec_mulVec, sub_mulVec (X.B.I.fmat n'), one_mulVec, mulVec_sub]
    abel
  rw [e2, hadd, hfix, sub_mulVec, one_mulVec, hsub, hv0, sub_zero]
end Formalism.L2.SG.PoincareInHH.Cut
