-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.HHParts.u_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:25:47.903553+00:00
-- url     : https://prove2.me/submissions/96bb0971-1d63-4292-87c0-935b7c15257b

import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_40.hex_92.Def_Formalism_LocalRingCardinality_KernelPlaceMeanBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Theorems.hex_8f.hex_0f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_szPol
import Theorems.hex_fe.hex_09.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_le
import Theorems.hex_2f.hex_bf.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_one_le_b
import Theorems.hex_41.hex_51.Thm_P2M_Formalism_MainNotions_DIV_Proofs_HHParts_Sc_le__5d62ad65d5b3
import Theorems.hex_a2.hex_14.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_bT_nonneg
import Theorems.hex_4d.hex_3b.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_bT_le
import Theorems.hex_66.hex_62.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_aT_bounds
import Theorems.hex_c7.hex_e2.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_P_le_pow
import Theorems.hex_a2.hex_4f.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_top_or
import Theorems.hex_05.hex_76.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_Pb_le
import Theorems.hex_5f.hex_5d.Thm_Formalism_MainNotions_DIV_Proofs_HHParts_k_two
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs Formalism.MainNotions.DIV.Proofs.HHParts
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
variable {L}
namespace Formalism.MainNotions.DIV.Proofs.HHParts
theorem _root_.solution (P5 : ParameterChoice' D L) (hN : SizeN L) (hK : SizeK L) (hLa : SizeLa L) (hBot : SizeBot L)
    (hDel : SizeDel L) (w : D.what₂.Word) (τ : D.what₂.Tau) (i : Fin D.R.k) :
    |(((D.hcW w τ).u i : ℚ) : ℝ)| ≤ 3 * szPol L ^ 5 * L.sc.b := by
  have hk2 := k_two hK
  have hSc := Sc_le' hN hK hDel
  have hSc0 := L.Sc_pos.le
  have hb := one_le_b L
  have hP := one_le_szPol L
  have hPb := Pb_le (L := L) 5 (by norm_num)
  have hkP := k_le L
  have hP5 : szPol L ≤ szPol L ^ 5 * L.sc.b := by
    have := P_le_pow (L := L) (b := 5) (by norm_num)
    have : 0 ≤ szPol L ^ 5 := by positivity
    nlinarith
  obtain ⟨iv, hiv⟩ := i
  by_cases h0 : iv = 0
  · subst h0
    have hk0 : 0 < D.R.k := by omega
    rw [D.hcW_first w τ hk0]
    rcases top_or τ with ⟨t, ht⟩ | hnt
    · rw [(L.top_u τ t hk0 ht).1]
      obtain ⟨a0, a1⟩ := aT_bounds hK t
      rw [abs_le]; constructor <;> nlinarith
    · have hk1 : 0 < D.R.k - 1 := by omega
      have c1 := P5.cloud_place_bound τ hk1 hnt
      have c2 := (D.hc τ).u_gt_v ⟨0, hk1⟩
      have c2' : (((D.hc τ).v ⟨0, hk1⟩ : ℚ) : ℝ) < (((D.hc τ).u ⟨0, hk0⟩ : ℚ) : ℝ) := by exact_mod_cast c2
      push_cast at c1
      obtain ⟨v0, v1⟩ := L.cloud_v τ ⟨0, hk1⟩
      rw [abs_le]; constructor <;> nlinarith
  · by_cases hl : iv = D.R.k - 1
    · subst hl
      have hk0 : 0 < D.R.k := by omega
      rw [D.hcW_last w τ hk0]
      rcases top_or τ with ⟨t, ht⟩ | hnt
      · rw [(L.top_u τ t hk0 ht).2]
        have hbt := bT_le hK hLa hBot t
        have hbt0 := bT_nonneg (L := L) t
        rw [abs_le]; constructor <;> nlinarith
      · have c := P5.uk_extreme τ hk2 hnt
        have c' : (((D.hc τ).u ⟨D.R.k - 1, by omega⟩ : ℚ) : ℝ) = (((D.hc τ).v ⟨D.R.k - 2, by omega⟩ : ℚ) : ℝ) - 1 / 2 := by
          rw [c]; push_cast; ring
        rw [c']
        obtain ⟨v0, v1⟩ := L.cloud_v τ ⟨D.R.k - 2, by omega⟩
        rw [abs_le]; constructor <;> nlinarith
    · obtain ⟨c0, c1⟩ := L.cloud_u w τ ⟨iv, hiv⟩ (by simp; omega) (by simp; omega)
      rw [abs_le]; constructor <;> nlinarith
end Formalism.MainNotions.DIV.Proofs.HHParts
