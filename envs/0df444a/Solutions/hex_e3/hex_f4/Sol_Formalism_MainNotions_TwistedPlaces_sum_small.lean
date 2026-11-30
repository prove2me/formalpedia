-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:26:39.245139+00:00
-- url     : https://prove2.me/submissions/1af10426-d8eb-4a6e-b0f3-48a6f9a1bdae

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_e3.hex_fb.Thm_Formalism_MainNotions_TwistedPlaces_lenB_split
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_18.hex_1a.Thm_Formalism_MainNotions_TwistedPlaces_sum_bb
import Theorems.hex_79.hex_f3.Thm_Formalism_MainNotions_TwistedPlaces_sum_eP
import Theorems.hex_d4.hex_22.Thm_Formalism_MainNotions_TwistedPlaces_sum_flat
import Theorems.hex_c2.hex_2e.Thm_Formalism_MainNotions_TwistedPlaces_sum_rowb
import Theorems.hex_57.hex_56.Thm_Formalism_MainNotions_TwistedPlaces_sum_rowc
import Theorems.hex_ed.hex_80.Thm_Formalism_MainNotions_TwistedPlaces_sum_rowd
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
open Classical
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, l.Prime ∧ l ≠ 2 ∧ l ≠ 3 ∧ (l : ℝ) ≤ lStar L) :
    ∑ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ 1000 * (C + 1) ^ 3 * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  have h5 : ∀ l ∈ T, 5 ≤ l := fun l hl => ge_five (hT l hl).1 (hT l hl).2.1 (hT l hl).2.2.1
  have hT1 : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ lStar L := fun l hl => ⟨by have := h5 l hl; omega, (hT l hl).2.2.2⟩
  have hT2 : ∀ l ∈ T, 2 ≤ l ∧ (l : ℝ) ≤ lStar L := fun l hl => ⟨by have := h5 l hl; omega, (hT l hl).2.2.2⟩
  have hbb := sum_bb L hC P hPar hL T hT1
  have hep := sum_eP L hC P hPar hL T hT1
  have hb := sum_rowb L hC P hPar hL (T.filter (cB L)) (fun l hl => by
    obtain ⟨hlT, hc⟩ := Finset.mem_filter.1 hl
    exact ⟨h5 l hlT, hc.2.1⟩)
  have hc := sum_rowc L hC P hPar hL (T.filter (cC L)) (fun l hl => (Finset.mem_filter.1 hl).2.2.2)
  have hd := sum_rowd L hC P hPar hL (T.filter (cD L)) (fun l hl => by
    obtain ⟨hlT, hcd⟩ := Finset.mem_filter.1 hl
    refine ⟨by have := h5 l hlT; omega, (hT l hlT).1.odd_of_ne_two (hT l hlT).2.1, ?_⟩
    by_contra ho
    push_neg at ho
    exact hcd.2.1 ⟨hcd.2.2, ho⟩)
  have hfl := sum_flat L hC P hPar hL T hT2
  have hpt : ∀ l ∈ T, Real.log l * (bbB L C + lenB L C l) ≤ Real.log l * bbB L C +
      ((3 + 2 * C) * D.R.f * D.R.m * (C * (Real.log l + hB L * (Real.log l / l) + Real.log (hB L))) +
      (if cB L l then 4 * D.R.f * C * D.R.r * (Real.log l * rowBr L l) else 0) +
      (if cC L l then 4 * D.R.f * C * D.R.r * hB L * (Real.log l / (l : ℝ) ^ 2) else 0) +
      (if cD L l then 4 * D.R.f * C * D.R.r * hB L * (Real.log l / (l : ℝ) ^ 2) else 0) +
      4 * D.R.f * C * D.R.r * (Real.log l * flatB L C l)) := by
    intro l hl
    have := lenB_split L hC (show 2 ≤ l by have := h5 l hl; omega)
    rw [mul_add]
    linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.sum_filter, ← Finset.mul_sum, ← Finset.mul_sum]
  have hm := m_ge_one D
  have hb1 := one_le_b L
  have hL1 := L_ge_one L
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  set X := (D.R.f : ℝ) * D.R.m * L.sc.b * large₂ L ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hLL : large₂ L ≤ large₂ L ^ 2 := by nlinarith
  have e1 : C * D.R.f * D.R.m * L.sc.b * large₂ L ≤ C * X := by
    rw [hX]; have : 0 ≤ C * D.R.f * D.R.m * L.sc.b := by positivity
    nlinarith
  have e2 : (3 + 2 * C) * D.R.f * D.R.m * (C * ∑ l ∈ T, (Real.log l + hB L * (Real.log l / l) + Real.log (hB L))) ≤
      11 * C * (3 + 2 * C) * X := by
    rw [hX]
    have : 0 ≤ (3 + 2 * C) * D.R.f * D.R.m * C := by positivity
    calc (3 + 2 * C) * D.R.f * D.R.m * (C * ∑ l ∈ T, (Real.log l + hB L * (Real.log l / l) + Real.log (hB L)))
        = ((3 + 2 * C) * D.R.f * D.R.m * C) * ∑ l ∈ T, (Real.log l + hB L * (Real.log l / l) + Real.log (hB L)) := by ring
      _ ≤ ((3 + 2 * C) * D.R.f * D.R.m * C) * (11 * L.sc.b * large₂ L ^ 2) := mul_le_mul_of_nonneg_left hep this
      _ = _ := by ring
  have hXb : 80 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 80 * C * X := by rw [hX]; ring
  have hXc : 64 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 64 * C * X := by rw [hX]; ring
  have hXd : 32 * C * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 32 * C * X := by rw [hX]; ring
  have hXf : 4 * C * (102 + 4 * (2 * C + 1) ^ 2) * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 =
      4 * C * (102 + 4 * (2 * C + 1) ^ 2) * X := by rw [hX]; ring
  have hK : C + 11 * C * (3 + 2 * C) + 80 * C + 64 * C + 32 * C + 4 * C * (102 + 4 * (2 * C + 1) ^ 2) ≤
      1000 * (C + 1) ^ 3 := by nlinarith
  have hfin : 1000 * (C + 1) ^ 3 * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 = 1000 * (C + 1) ^ 3 * X := by rw [hX]; ring
  rw [hfin]
  have : (C + 11 * C * (3 + 2 * C) + 80 * C + 64 * C + 32 * C + 4 * C * (102 + 4 * (2 * C + 1) ^ 2)) * X ≤
      1000 * (C + 1) ^ 3 * X := mul_le_mul_of_nonneg_right hK hX0
  have e1' : ∑ l ∈ T, Real.log l * bbB L C ≤ C * X := hbb.trans e1
  linarith
end Formalism.MainNotions.TwistedPlaces
