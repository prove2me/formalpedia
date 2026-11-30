-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.rank_height_ranges
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:48.363281+00:00
-- url     : https://prove2.me/submissions/38c94870-647a-4d82-866b-a57b4fcf892c

import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_e1.hex_d7.Def_Formalism_FlagUnipotentLattices_ThirdHeightFromSecond
import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_5b.hex_37.Thm_Formalism_HermitianLatticeCounting_Final_S8_explicitC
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (k r : ℕ) (b : Fin (2 * r + 2) → ℝ) (hk : 1 ≤ k) (hG : GapBig k r b) :
    ∃ h : ℝ, LowGapGe h r b ∧
      120 * (rk48 k r : ℝ) * (((r : ℝ) + 1) * Real.sqrt ((r : ℝ) + 1)) ≤ h ∧
      16 * (((rk48 k r ^ 2 / 2 + 1 : ℕ) : ℝ)) * Real.sqrt ((r : ℝ) + 1) + 16 * ((rk48 k r : ℝ) - 1) * ((r : ℝ) + 1) < h ∧
      16 * (rk48 k r : ℝ) ^ 2 * Real.sqrt ((r : ℝ) + 1) ≤ h := by
  obtain ⟨t, -, ht, -, hgap⟩ := hG
  set n : ℕ := rk48 k r with hn
  have hn2 : 2 ≤ n := by simp only [hn, rk48]; omega
  have hq : ((r : ℝ) + 1) ≤ (n : ℝ) / 2 := by
    have : 2 * (r + 1) ≤ n := by simp only [hn, rk48]; omega
    have h' : ((2 * (r + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    push_cast at h'
    linarith
  obtain ⟨e1, e2, e3⟩ := Formalism.HermitianLatticeCounting.Final.S8.explicitC n ((r : ℝ) + 1)
    (2 * ((n + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 + (t : ℝ) + 3) hn2 (by positivity) hq
  have hM : 3 * (n : ℝ) ≤ ((n + (2 * r + 2) * t : ℕ) : ℝ) := by
    have : 3 * n ≤ n + (2 * r + 2) * t := by nlinarith
    exact_mod_cast this
  have hM3 : (3 * (n : ℝ)) ^ 3 ≤ ((n + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hM 3
  have hbig : 43 * ((n : ℝ) ^ 2 * Real.sqrt n) ≤ 2 * ((n + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 + (t : ℝ) + 3 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 3 := by positivity
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := by positivity
    nlinarith
  obtain ⟨f1, f2, f3⟩ := e3 hbig
  refine ⟨2 * ((n + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 + (t : ℝ) + 3, fun j hj => (hgap j hj).le, f1, ?_, f3⟩
  linarith
end Formalism.MainNotions.LeviCoordinates
