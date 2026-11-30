-- Prove2me | solution 1 for Formalism.MainNotions.PDVN.sizeCondition_of_dominance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:09.54229+00:00
-- url     : https://prove2.me/submissions/329f220e-aa87-4840-94da-a5d4bd264a72

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_76.hex_69.Def_Formalism_SharpRestriction_Divisibility_CartierLocalBounds
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVN
variable (D : Formalism.BasicNotions.D7)
attribute [instance] PtTie.acgHA PtTie.modHA PtTie.acgLA PtTie.modLA
namespace Formalism.MainNotions.PDVN
theorem _root_.solution (L : SizeData₂ D) {P : ParameterChoice' D L} (PT : ParamsT D L P) {CP : ℝ} (hD : DomON D L PT.nWn CP) : SizeConditionTwenty D L := by
  unfold SizeConditionTwenty
  have hZdef : zBase L = (D.R.f : ℝ) * (D.R.r : ℝ) * L.sc.L := rfl
  have hCbN : (0 : ℝ) ≤ PT.CbN := by linarith [PT.CbN_ge]
  have hb0 : 0 ≤ L.sc.b := by
    refine le_trans ?_ PT.b_ge
    positivity
  have hnV : ((D.R.r + D.R.t : ℕ) : ℝ) = PT.nP + PT.TO * PT.nWn := by
    rw [PT.split]
    push_cast
    ring
  rcases le_or_gt (zBase L) 0 with hZ0 | hZ0
  · have h1 : 10 ^ 4 * zBase L * ((D.R.r + D.R.t : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  · have hr : 1 ≤ D.R.r := by
      rcases Nat.eq_zero_or_pos D.R.r with h | h
      · rw [hZdef, h] at hZ0
        simp at hZ0
      · exact h
    have hf : 1 ≤ D.R.f := by
      rcases Nat.eq_zero_or_pos D.R.f with h | h
      · rw [hZdef, h] at hZ0
        simp at hZ0
      · exact h
    have hTOn : 2501 ≤ PT.TO := by
      have h1 : 2501 ≤ D.R.r + 2 * (2 * 5 ^ 4 * D.R.r) * (PT.Dp + 1) := by nlinarith
      exact h1.trans PT.order_ge_rank_bound
    have hTO : (2501 : ℝ) ≤ PT.TO := by exact_mod_cast hTOn
    have hnWn : 2 ≤ PT.nWn := by
      have h1 : 2 ≤ D.R.f * D.R.r * (D.R.r + 1) :=
        calc 2 = 1 * 1 * (1 + 1) := rfl
          _ ≤ D.R.f * D.R.r * (D.R.r + 1) := Nat.mul_le_mul (Nat.mul_le_mul hf hr) (Nat.add_le_add_right hr 1)
      exact h1.trans PT.nW_lo.1
    have hnW : (2 : ℝ) ≤ PT.nWn := by exact_mod_cast hnWn
    have hPP2 : (2 : ℝ) ≤ PT.PP := hnW.trans PT.nW_le
    have hnP : (PT.nP : ℝ) ≤ PT.nWn := by exact_mod_cast PT.nW_lo.2.2
    have hnV_le : ((D.R.r + D.R.t : ℕ) : ℝ) ≤ 2 * PT.TO * PT.PP := by
      rw [hnV]
      nlinarith [PT.nW_le]
    have hsq : L.sc.b = L.sc.b ^ (1 / 2 : ℝ) * L.sc.b ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hb0]
    have hZPP : 2 * 10 ^ 4 * zBase L ≤ PT.PP ^ 3 * (PT.TO : ℝ) ^ 2 := by
      have hT2 : (2501 : ℝ) ^ 2 ≤ (PT.TO : ℝ) ^ 2 := by nlinarith
      have hP3 : PT.PP ≤ PT.PP ^ 3 := by
        have h4 : (4 : ℝ) ≤ PT.PP ^ 2 := by nlinarith
        calc PT.PP = PT.PP * 1 := (mul_one _).symm
          _ ≤ PT.PP * PT.PP ^ 2 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ = PT.PP ^ 3 := by ring
      have hP3' : (2 : ℝ) ≤ PT.PP ^ 3 := hPP2.trans hP3
      rcases le_or_gt (zBase L) 1 with h1 | h1
      · have hm := mul_le_mul hP3' hT2 (by norm_num) (by linarith)
        linarith
      · have hrp : zBase L ≤ zBase L ^ PT.eP := by
          calc zBase L = zBase L ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ zBase L ^ PT.eP := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [PT.eP_ge])
        have hpos : 0 ≤ zBase L ^ PT.eP := Real.rpow_nonneg hZ0.le _
        have hPPZ : zBase L ≤ PT.PP := by
          rw [PT.PP_eq]
          nlinarith [PT.one_le_CP]
        have hm := mul_le_mul (hPPZ.trans hP3) hT2 (by norm_num) (by linarith)
        linarith
    calc 10 ^ 4 * zBase L * ((D.R.r + D.R.t : ℕ) : ℝ) ≤ 10 ^ 4 * zBase L * (2 * PT.TO * PT.PP) := by
          gcongr
      _ = (2 * 10 ^ 4 * zBase L) * (PT.TO * PT.PP) := by ring
      _ ≤ L.sc.b ^ (1 / 2 : ℝ) * L.sc.b ^ (1 / 2 : ℝ) :=
          mul_le_mul (hZPP.trans PT.precision_cube_order_sq_le_sqrt) PT.TO_PP' (mul_nonneg (Nat.cast_nonneg _) (by linarith))
            (Real.rpow_nonneg hb0 _)
      _ = L.sc.b := hsq.symm
end Formalism.MainNotions.PDVN
