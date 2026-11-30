-- Prove2me | solution 1 for MassDataIdxSteps.rc_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:25:54.923033+00:00
-- url     : https://prove2.me/submissions/1d18723f-2c5b-4eee-a26e-13a7ef678e31

import Definitions.hex_51.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SplitLatticeBasisExists
import Definitions.hex_23.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_PsiVIteOne
import Theorems.hex_c4.hex_ac.Thm_MassDataIdxSteps_fin_dir
import Theorems.hex_99.hex_c4.Thm_MassDataIdxSteps_fin_sym
import Theorems.hex_cf.hex_f5.Thm_MassDataIdxSteps_psiV_ite_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_6d.Thm_MassDataIdxSteps_cong_dir
import Theorems.hex_3f.hex_15.Thm_MassDataIdxSteps_cong_sym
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
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm MassDataIdxRed MassDataIdxSpl Matrix
  MassDataIdxFrA MassDataIdxAdA
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
  (Q : GL (IdxD D) (FpX X p))
namespace MassDataIdxSteps
theorem _root_.solution (hθ : IsSplitEquiv X p θ) (hε : θ (epsP X p) = (1, 0)) (hL : LatBasis X p θ (reindex₂ X p Q))
    (s t : IdxD D) :
    ∃ z : OvA X p, sgnV X p s * (crd2 X p θ Q (PI.FinKW.vecV X.B.I p.1 (rowV X s)) ⬝ᵥ
      crd1 X p θ Q (PI.FinKW.vecV X.B.I p.1 (colV X t))) =
      (1 : Matrix (IdxD D) (IdxD D) (FpX X p)) s t + ((gOf p : ℕ) : FpX X p) * (z : FpX X p) := by
  have hg := X.gramIntegral
  have hz := X.formsAtZero
  have hW := X.weightVectorsIntegral
  rcases s with a | ((i | u) | c) <;> rcases t with b | ((j | v) | c') <;> simp only [rowV, colV, sgnV, one_mul]
  · obtain ⟨z, e⟩ := cong_sym X p θ Q hθ hL _ _ _ (hg b a).2.2
    refine ⟨z, ?_⟩
    rw [e, psiV_ite_one]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ ((hW j).2.2 a).2.1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ (hz.2 a).2
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ (hg a (Fin.rev c')).2.1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_sym X p θ Q hθ hL _ _ ((hW i).2.2 b).2.2.1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := cong_dir X p θ Q hθ hL _ _ _ (X.bw_dual i j)
    refine ⟨z, ?_⟩
    rw [e]
    by_cases hij : i = j
    · subst hij
      simp only [if_true]
      have : PI.FinKW.psiV X.B.I p.1 X.ew = epsP X p := rfl
      rw [this, hε]
      simp
    · simp [hij]
  · obtain ⟨z, e⟩ := fin_sym X p θ Q hθ hL _ _ (hW i).2.1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_sym X p θ Q hθ hL _ _ ((hW i).2.2 (Fin.rev c')).2.2.2
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_sym X p θ Q hθ hL _ _ (hz.2 b).1
    exact ⟨-z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ (hW j).1
    exact ⟨-z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := cong_dir X p θ Q hθ hL _ _ (-1) (by rw [sub_neg_eq_add]; exact hz.1)
    refine ⟨-z, ?_⟩
    rw [e]
    simp
    ring
  · obtain ⟨z, e⟩ := fin_sym X p θ Q hθ hL _ _ (hz.2 (Fin.rev c')).2
    exact ⟨-z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ (hg (Fin.rev c) b).1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ ((hW j).2.2 (Fin.rev c)).1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := fin_dir X p θ Q hθ hL _ _ (hz.2 (Fin.rev c)).1
    exact ⟨z, by rw [e]; simp⟩
  · obtain ⟨z, e⟩ := cong_dir X p θ Q hθ hL _ _ _ (hg (Fin.rev c) (Fin.rev c')).2.2
    refine ⟨z, ?_⟩
    rw [e, psiV_ite_one]
    by_cases hcc : c = c'
    · subst hcc; simp
    · simp [hcc]
end MassDataIdxSteps
