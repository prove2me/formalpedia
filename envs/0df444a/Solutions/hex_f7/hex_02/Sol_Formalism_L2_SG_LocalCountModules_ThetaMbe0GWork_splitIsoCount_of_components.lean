-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.splitIsoCount_of_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:23.41413+00:00
-- url     : https://prove2.me/submissions/f1db27a4-5c24-411e-b5de-38d5d6d0bc06

import Definitions.hex_45.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_HeadMapCj
import Definitions.hex_e7.hex_9c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_Development
import Definitions.hex_e8.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_SplitIsoCountOfComponents
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_61.hex_07.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gHyp_cj
import Theorems.hex_86.hex_73.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_ind_det
import Theorems.hex_53.hex_d4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_kapEq_cj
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hZ : StepZsig0) (h0 : StepSplit) (h1 : FirstIsometryForward) (h2 : FirstIsometryBackward) (h3 : FirstIsometryUniqueness)
    (h4 : StepDu) (h5 : StepDuU) : SplitIsometryCountIntegral := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' hT huv hc Zh₁ Zh₂ Z₁ Z₂ e₁ e₂ u₁ u₂ s₁ s₂
  obtain ⟨⟨TT, hTT⟩, hZ₁, Zσ₁, hσ₁⟩ := hZ F E M g hs r T T' hT huv hc Zh₁ Z₁ e₁ u₁ s₁
  obtain ⟨_, hZ₂, Zσ₂, hσ₂⟩ := hZ F E M g hs r T T' hT huv hc Zh₂ Z₂ e₂ u₂ s₂
  let W₁ : M.Mat (r + 1) := ⟨Z₁, hZ₁⟩
  let W₂ : M.Mat (r + 1) := ⟨Z₂, hZ₂⟩
  have gh : ∀ {Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E} {W Wσ : M.Mat (r + 1)},
      W.Z.map M.R.subtype = HermSp.ZZplusOf M Zh T T' →
      Wσ.Z.map M.R.subtype = HermSp.ZZplusOf M (Zh.map M.L.cj) T T' →
      IsUnit Zh.det → (Zh.submatrix Fin.castSucc Fin.castSucc).det = 0 →
      GHyp M g T T' TT Zh W Wσ := by
    intro Zh W Wσ hW hWσ hu hz
    refine ⟨huv, hc, hTT, hW, hWσ, hu, ?_⟩
    rw [hz, map_zero, zero_mul, mul_zero, sub_zero]
    exact hu.mul (hu.map M.L.cj)
  have G₁ : GHyp M g T T' TT Zh₁ W₁ Zσ₁ := gh e₁ hσ₁ u₁ s₁
  have G₂ : GHyp M g T T' TT Zh₂ W₂ Zσ₂ := gh e₂ hσ₂ u₂ s₂
  have K : KapEq Zh₁ Zh₂ := by
    unfold KapEq
    rw [s₁, s₂, mul_zero, mul_zero]
  have Gσ₁ := gHyp_cj G₁
  have Gσ₂ := gHyp_cj G₂
  have Kσ := kapEq_cj (M := M) K
  rw [h0 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K]
  refine Nat.card_eq_of_bijective
    (fun p => (h1 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K p.1.1 p.2.1 p.2.2.2.1).choose)
    ⟨?_, ?_⟩
  · intro p p' hpp
    have i1 := (h1 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K p.1.1 p.2.1 p.2.2.2.1).choose_spec
    have i2 := (h1 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K p'.1.1 p'.2.1 p'.2.2.2.1).choose_spec
    simp only at hpp
    rw [hpp] at i1
    have q1 : p.1.1 = p'.1.1 := ind_det hs _ _ _ i1 i2
    have hb := p'.2.2.2.2.2
    rw [← q1] at hb
    have q2 : p.1.2 = p'.1.2 :=
      h5 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K p.1.1 p.1.2 p'.1.2 p.2.2.2.2.2 hb
    exact Subtype.ext (Prod.ext q1 q2)
  · intro γ
    obtain ⟨θ₁, o₁, m₁, i₁⟩ := h2 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K γ
    obtain ⟨γ', hγ'⟩ := h4 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K γ
    obtain ⟨θ₂, o₂, m₂, i₂⟩ := h2 F E M g hs r T T' TT (Zh₁.map M.L.cj) (Zh₂.map M.L.cj)
      Zσ₁ Zσ₂ W₁ W₂ Gσ₁ Gσ₂ Kσ γ'
    refine ⟨⟨(θ₁, θ₂), o₁, o₂, m₁, m₂, hγ' θ₁ θ₂ i₁ i₂⟩, ?_⟩
    exact h3 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K θ₁ _ γ
      (h1 F E M g hs r T T' TT Zh₁ Zh₂ W₁ W₂ Zσ₁ Zσ₂ G₁ G₂ K θ₁ o₁ m₁).choose_spec i₁
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
