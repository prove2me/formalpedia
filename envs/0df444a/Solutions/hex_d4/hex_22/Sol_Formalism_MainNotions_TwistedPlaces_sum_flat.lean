-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.sum_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:14:38.894903+00:00
-- url     : https://prove2.me/submissions/9e6c2fce-f2d9-4f7b-877c-0661d548d0ff

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_2a.hex_51.Thm_Formalism_MainNotions_TwistedPlaces_r_le_two_k
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_81.hex_e3.Thm_Formalism_MainNotions_TwistedPlaces_placeWeight_add_eta_le
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_e6.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_lStar_part2
import Theorems.hex_47.hex_6c.Thm_Formalism_MainNotions_TwistedPlaces_log_lStar_le
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar
import Theorems.hex_d9.hex_da.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb__le_19d489dab6ad
import Theorems.hex_a0.hex_1d.Thm_Formalism_MainNotions_TwistedPlaces_band_pt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_03.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_div_le
import Theorems.hex_3b.hex_a7.Thm_Formalism_MainNotions_TwistedPlaces_Sums_sum_log_le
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
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution (T : Finset ℕ) (hT : ∀ l ∈ T, 2 ≤ l ∧ (l : ℝ) ≤ lStar L) :
    ∑ l ∈ T, 4 * D.R.f * C * D.R.r * (Real.log l * flatB L C l) ≤
      4 * C * (102 + 4 * (2 * C + 1) ^ 2) * D.R.f * D.R.m * L.sc.b * large₂ L ^ 2 := by
  classical
  have hls := seven_lt_lStar L P
  have hT1 : ∀ l ∈ T, 1 ≤ l ∧ (l : ℝ) ≤ lStar L := fun l hl => ⟨by have := (hT l hl).1; omega, (hT l hl).2⟩
  have h1 := Sums.sum_log_le T (lStar L) (by linarith)
  have h2 := Sums.sum_log_div_le T (lStar L) (by linarith)
  rw [Finset.filter_true_of_mem hT1] at h1 h2
  have hlog := log_lStar_le L
  have hL1 := L_ge_one L
  have hm := m_ge_one D
  have hb := one_le_b L
  have hlog2 : (1 + Real.log (lStar L)) ^ 2 ≤ 4 * large₂ L ^ 2 := by
    have : 0 ≤ Real.log (lStar L) := Real.log_nonneg (by linarith)
    nlinarith
  set F := fun l : ℕ => (D.R.r : ℝ) * (wP L + eta₃ L) * (Real.log l / l) + (D.R.r : ℝ) * (L.Sc + large₂ L) * Real.log l +
    (16 * D.R.m * L.sc.b * (Real.log l / l) + (if (l : ℝ) ≤ 2 * C then 4 * D.R.m * L.sc.b * Real.log l else 0))
    with hF
  have hpt : ∀ l ∈ T, (D.R.r : ℝ) * (Real.log l * flatB L C l) ≤ F l := by
    intro l hl
    have hb2 := band_pt L hC P hPar hL (hT l hl).1
    have heq : (D.R.r : ℝ) * (Real.log l * flatB L C l) = (D.R.r : ℝ) * (wP L + eta₃ L) * (Real.log l / l) +
        (D.R.r : ℝ) * (L.Sc + large₂ L) * Real.log l + Real.log l * ((D.R.r : ℝ) * eta₃ L * bandI L C l) := by
      unfold flatB; ring
    rw [heq, hF]
    linarith
  have hsF : ∑ l ∈ T, F l ≤ (102 + 4 * (2 * C + 1) ^ 2) * D.R.m * L.sc.b * large₂ L ^ 2 := by
    simp only [hF, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrb := rb'_le L hC P hPar hL
    have hwe := placeWeight_add_eta_le L P
    have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
    have hs0 : 0 ≤ ∑ l ∈ T, Real.log l / l := Finset.sum_nonneg (fun l _ => by positivity)
    have e1 : (D.R.r : ℝ) * (wP L + eta₃ L) * ∑ l ∈ T, Real.log l / l ≤ 36 * D.R.m * L.sc.b * large₂ L ^ 2 := by
      calc (D.R.r : ℝ) * (wP L + eta₃ L) * ∑ l ∈ T, Real.log l / l
          ≤ (D.R.r : ℝ) * (9 * L.sc.b') * (4 * large₂ L ^ 2) := by
            have hb'0 := b'_pos L
            exact mul_le_mul (mul_le_mul_of_nonneg_left hwe hr0) (h2.trans hlog2) hs0 (by positivity)
        _ = 36 * ((D.R.r : ℝ) * L.sc.b') * large₂ L ^ 2 := by ring
        _ ≤ 36 * (D.R.m * L.sc.b) * large₂ L ^ 2 := by gcongr
        _ = 36 * D.R.m * L.sc.b * large₂ L ^ 2 := by ring
    have e2 : (D.R.r : ℝ) * (L.Sc + large₂ L) * ∑ l ∈ T, Real.log l ≤ 2 * D.R.m * L.sc.b * large₂ L ^ 2 := by
      have hp2 := lStar_part2 L
      have hn2 : (1 : ℝ) ≤ (D.R.n : ℝ) ^ 2 := by have := n_ge_one D; nlinarith
      have hk := r_le_two_k D
      have ht : (0 : ℝ) ≤ D.R.t := by positivity
      have hS := L.Sc_pos
      have hls0 := lStar_pos L
      have hA : (D.R.r : ℝ) * (L.Sc + large₂ L) * lStar L ≤ 2 * D.R.m * L.sc.b := by
        have : (D.R.r : ℝ) * (L.Sc + large₂ L) * lStar L ≤ 2 * (lStar L * ((D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 *
            (L.Sc + D.R.t + large₂ L))) := by
          have hk0 : (0 : ℝ) ≤ D.R.k := by positivity
          have e : (D.R.r : ℝ) * (L.Sc + large₂ L) ≤ 2 * ((D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L)) := by
            have h1' : (D.R.r : ℝ) * (L.Sc + large₂ L) ≤ 2 * D.R.k * (L.Sc + large₂ L) :=
              mul_le_mul_of_nonneg_right hk (by linarith)
            have h2' : (D.R.k : ℝ) * (L.Sc + large₂ L) ≤ (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L) := by
              have : (L.Sc + large₂ L) ≤ (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L) := by nlinarith
              calc (D.R.k : ℝ) * (L.Sc + large₂ L) ≤ (D.R.k : ℝ) * ((D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L)) :=
                    mul_le_mul_of_nonneg_left this hk0
                _ = _ := by ring
            linarith
          calc (D.R.r : ℝ) * (L.Sc + large₂ L) * lStar L ≤ 2 * ((D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L)) * lStar L :=
                mul_le_mul_of_nonneg_right e hls0.le
            _ = _ := by ring
        linarith
      calc (D.R.r : ℝ) * (L.Sc + large₂ L) * ∑ l ∈ T, Real.log l
          ≤ (D.R.r : ℝ) * (L.Sc + large₂ L) * (lStar L * large₂ L) := by
            gcongr
            exact h1.trans (mul_le_mul_of_nonneg_left hlog (by linarith))
        _ = (D.R.r : ℝ) * (L.Sc + large₂ L) * lStar L * large₂ L := by ring
        _ ≤ 2 * D.R.m * L.sc.b * large₂ L := by gcongr
        _ ≤ 2 * D.R.m * L.sc.b * large₂ L ^ 2 := by
            have : large₂ L ≤ large₂ L ^ 2 := by nlinarith
            gcongr
    have e3 : 16 * D.R.m * L.sc.b * ∑ l ∈ T, Real.log l / l ≤ 64 * D.R.m * L.sc.b * large₂ L ^ 2 := by
      calc 16 * D.R.m * L.sc.b * ∑ l ∈ T, Real.log l / l ≤ 16 * D.R.m * L.sc.b * (4 * large₂ L ^ 2) := by
            gcongr; exact h2.trans hlog2
        _ = _ := by ring
    have e4 : ∑ l ∈ T, (if (l : ℝ) ≤ 2 * C then 4 * D.R.m * L.sc.b * Real.log l else 0) ≤
        4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hY : (1 : ℝ) ≤ 2 * C + 1 := by linarith
      have hs := Sums.sum_log_le (T.filter (fun l : ℕ => (l : ℝ) ≤ 2 * C)) (2 * C + 1) hY
      rw [Finset.filter_true_of_mem (fun l hl => ⟨by have := (hT l (Finset.mem_filter.1 hl).1).1; omega,
        by have := (Finset.mem_filter.1 hl).2; linarith⟩)] at hs
      have hlY : Real.log (2 * C + 1) ≤ 2 * C + 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * C + 1 by linarith); linarith
      calc 4 * D.R.m * L.sc.b * ∑ l ∈ T.filter (fun l : ℕ => (l : ℝ) ≤ 2 * C), Real.log l
          ≤ 4 * D.R.m * L.sc.b * ((2 * C + 1) * (2 * C + 1)) := by
            gcongr
            exact hs.trans (mul_le_mul_of_nonneg_left hlY (by linarith))
        _ = 4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b := by ring
    have hmb : 0 ≤ (D.R.m : ℝ) * L.sc.b := by positivity
    have hL2 : 1 ≤ large₂ L ^ 2 := by nlinarith
    have e4' : 4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b ≤ 4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b * large₂ L ^ 2 := by
      have : 0 ≤ 4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b := by positivity
      nlinarith
    have : (102 + 4 * (2 * C + 1) ^ 2) * D.R.m * L.sc.b * large₂ L ^ 2 =
        36 * D.R.m * L.sc.b * large₂ L ^ 2 + 2 * D.R.m * L.sc.b * large₂ L ^ 2 + 64 * D.R.m * L.sc.b * large₂ L ^ 2 +
        4 * (2 * C + 1) ^ 2 * D.R.m * L.sc.b * large₂ L ^ 2 := by ring
    linarith
  have hf : (0 : ℝ) ≤ D.R.f := by positivity
  calc ∑ l ∈ T, 4 * D.R.f * C * D.R.r * (Real.log l * flatB L C l)
      = 4 * D.R.f * C * ∑ l ∈ T, (D.R.r : ℝ) * (Real.log l * flatB L C l) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun l _ => by ring)
    _ ≤ 4 * D.R.f * C * ∑ l ∈ T, F l := by
        gcongr with l hl; exact hpt l hl
    _ ≤ 4 * D.R.f * C * ((102 + 4 * (2 * C + 1) ^ 2) * D.R.m * L.sc.b * large₂ L ^ 2) := by gcongr
    _ = _ := by ring
end Formalism.MainNotions.TwistedPlaces
