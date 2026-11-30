-- Prove2me | solution 1 for Formalism.MainNotions.DIV.JetSit.depth_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:13.437144+00:00
-- url     : https://prove2.me/submissions/b1b8242d-e5a2-4ae2-93b2-da3e04a2d5dd

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
open Formalism.MainNotions.DIV.JetSit
variable {D : D7} {P : ModuliIntegralCharts.Prov D} {l q DF : ℕ} (S : JetSit D P l q DF)
namespace Formalism.MainNotions.DIV.JetSit
theorem _root_.solution (hl : l.Prime) (h : ModuliIntegralCharts.LinkConditions D P) (a b : ℝ)
    (ha : IsLUB S.thetaNorms ((l : ℝ) ^ (-a))) (hb : IsLUB S.germNorms ((l : ℝ) ^ (-b))) :
    a ≤ b + (P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y := by
  obtain ⟨_, H⟩ := h S.w l hl q DF S.nW S.hq S.hDF S.y
  obtain ⟨t, ht, hv⟩ := H S.sg S.hsg
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  have hl0 : (0 : ℝ) < l := by linarith
  have htpos : 0 < ‖t‖ := lt_of_lt_of_le (Real.rpow_pos_of_pos hl0 _) ht
  have key : ∀ u ∈ ModuliIntegralCharts.Ospan (C := ((P.loc S.w l).fld S.y).C)
      ((P.loc S.w l).secJet S.y ((P.loc S.w l).latStd S.nW) q DF S.sg), ‖S.ev u‖ ≤ (l : ℝ) ^ (-a) := by
    intro u hu
    unfold ModuliIntegralCharts.Ospan at hu
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨α, hα, s, ⟨x, rfl⟩, rfl⟩ := hu
      rw [map_smul, smul_eq_mul, norm_mul]
      calc _ ≤ 1 * (l : ℝ) ^ (-a) := mul_le_mul hα (ha.1 ⟨x, rfl⟩) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    | zero => rw [map_zero, norm_zero]; exact (Real.rpow_pos_of_pos hl0 _).le
    | add u v _ _ hu hv =>
      rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
    | neg u _ hu => rwa [map_neg, norm_neg]
  have ub : (l : ℝ) ^ (-b) ≤ (l : ℝ) ^ (-a) / ‖t‖ := hb.2 (by
    rintro _ ⟨v, hv', rfl⟩
    rw [le_div_iff₀ htpos]
    have := key _ (hv v hv')
    rwa [map_smul, smul_eq_mul, norm_mul, mul_comm] at this)
  have h2 : (l : ℝ) ^ (-b) ≤
      (l : ℝ) ^ (-a + (P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y) := by
    refine ub.trans ?_
    rw [div_le_iff₀ htpos, Real.rpow_add hl0, mul_assoc]
    have h3 : 1 ≤ (l : ℝ) ^ ((P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y) * ‖t‖ := by
      calc (1 : ℝ) = (l : ℝ) ^ ((P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y) *
            (l : ℝ) ^ (-((P.loc S.w l).cJ S.y q DF * (P.loc S.w l).phiCy S.y)) := by
              rw [← Real.rpow_add hl0]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left ht (Real.rpow_pos_of_pos hl0 _).le
    calc (l : ℝ) ^ (-a) = (l : ℝ) ^ (-a) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hl0 _).le
  have h4 := (Real.rpow_le_rpow_left_iff hl1).1 h2
  linarith
end Formalism.MainNotions.DIV.JetSit
