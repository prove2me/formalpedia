-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.br_exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:43:31.473838+00:00
-- url     : https://prove2.me/submissions/903a6337-77fa-4d59-b7b0-96c703e52452

import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_83.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_EpsteinZeta_Homothety
import Definitions.hex_41.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_BrExistsSqInv
import Theorems.hex_d5.hex_88.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_smul_lattice
import Theorems.hex_d4.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g3_smul_lattice
import Theorems.hex_e2.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_exists_sq_inv
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_jL_eq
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive LinkPer KroneckerLimit DedekindFactor)
open Formalism.MainNotions.TaylorLogMetric (lamConj lamOf embT meanLogOm DataIn tor0 IsCurveIdeal IsDiscriminantTwelfthRootOfIdealLattice per22 logOmVal)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution (Λ₀ : AddSubgroup ℂ) (h0 : discr Λ₀ ≠ 0) (a b : ℂ)
    (hab : a ^ 3 - 27 * b ^ 2 ≠ 0) (hj : 1728 * a ^ 3 / (a ^ 3 - 27 * b ^ 2) = jL Λ₀) :
    ∃ c : ℂ, c ≠ 0 ∧ g2 (c • Λ₀) = a ∧ g3 (c • Λ₀) = b := by
  rw [br_jL_eq] at hj
  set G := g2 Λ₀ with hG
  set H := g3 Λ₀ with hH
  have hD : discr Λ₀ = G ^ 3 - 27 * H ^ 2 := rfl
  rw [hD] at hj h0
  have key : a ^ 3 * H ^ 2 = G ^ 3 * b ^ 2 := by
    rw [div_eq_div_iff hab h0] at hj
    linear_combination -hj / 46656

  suffices hu : ∃ u : ℂ, u ≠ 0 ∧ u ^ 2 * G = a ∧ u ^ 3 * H = b by
    obtain ⟨u, hu0, hua, hub⟩ := hu
    obtain ⟨c, hc0, hcu⟩ := br_exists_sq_inv u hu0
    refine ⟨c, hc0, ?_, ?_⟩
    · rw [g2_smul_lattice Λ₀ c hc0, ← hG, ← hua, ← hcu]; ring
    · rw [g3_smul_lattice Λ₀ c hc0, ← hH, ← hub, ← hcu]; ring
  by_cases hG0 : G = 0
  · have hH0 : H ≠ 0 := by rintro hH0; apply h0; rw [hG0, hH0]; ring
    have ha : a = 0 := by
      rw [hG0] at key
      have : a ^ 3 * H ^ 2 = 0 := by rw [key]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.1 h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hH0
    have hb : b ≠ 0 := by rintro rfl; apply hab; rw [ha]; ring
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (b / H) (by norm_num : 0 < 3)
    refine ⟨u, ?_, by rw [hG0, ha]; ring, by rw [hu]; field_simp⟩
    rintro rfl; simp at hu; exact (div_ne_zero hb hH0) hu.symm
  by_cases hH0 : H = 0
  · have hb : b = 0 := by
      rw [hH0] at key
      have : G ^ 3 * b ^ 2 = 0 := by rw [← key]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hG0
      · exact pow_eq_zero_iff (by norm_num) |>.1 h
    have ha : a ≠ 0 := by rintro rfl; apply hab; rw [hb]; ring
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (a / G) (by norm_num : 0 < 2)
    refine ⟨u, ?_, by rw [hu]; field_simp, by rw [hH0, hb]; ring⟩
    rintro rfl; simp at hu; exact (div_ne_zero ha hG0) hu.symm
  have ha : a ≠ 0 := by
    rintro rfl
    have : G ^ 3 * b ^ 2 = 0 := by rw [← key]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact hG0 (pow_eq_zero_iff (by norm_num) |>.1 h)
    · apply hab; rw [pow_eq_zero_iff (by norm_num) |>.1 h]; ring
  have hb : b ≠ 0 := by
    rintro rfl
    have : a ^ 3 * H ^ 2 = 0 := by rw [key]; ring
    rcases mul_eq_zero.1 this with h | h
    · apply hab; rw [pow_eq_zero_iff (by norm_num) |>.1 h]; ring
    · exact hH0 (pow_eq_zero_iff (by norm_num) |>.1 h)
  refine ⟨b * G / (a * H), div_ne_zero (mul_ne_zero hb hG0) (mul_ne_zero ha hH0), ?_, ?_⟩
  · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (mul_ne_zero ha hH0))]
    linear_combination -key
  · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (mul_ne_zero ha hH0))]
    linear_combination (-b * H) * key
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
