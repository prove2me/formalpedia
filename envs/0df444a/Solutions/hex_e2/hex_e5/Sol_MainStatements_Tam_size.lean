-- Prove2me | solution 1 for MainStatements.Tam.size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:26:45.846081+00:00
-- url     : https://prove2.me/submissions/5583d1af-ac6e-44a7-bafa-767d51b23cf5

import Definitions.hex_2d.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_TubeSt
import Definitions.hex_d2.hex_f9.Def_Development_WeilBound_RepresentationTheoryGL_TubeMeasures_DisjointTubes_FormalDegreeRankTwo_FinrankEqTwoFdeg
import Theorems.hex_44.hex_36.Thm_MainStatements_Tam_Z_finrank_eq_two_fdeg
import Theorems.hex_5f.hex_56.Thm_MainStatements_Tam_Z_one_le_dE
import Theorems.hex_a1.hex_51.Thm_MainStatements_Tam_Z_massLev2_eq
import Theorems.hex_b5.hex_ae.Thm_MainStatements_Tam_Z_log_consts
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2a.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_pf
import Theorems.hex_33.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx7_pf
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev Formalism.IndefR.Datum GlobalTheory.AdelicScalar
open GlobalTheory.CovTop.VolUp
open scoped ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace MainStatements.Tam
theorem _root_.solution : SizeSt := by
  unfold MainStatements.Tam.SizeSt
  intro E _ _ _ r M L hr hM hL hfr hMl hd
  have hn := MainStatements.Tam.Z.finrank_eq_two_fdeg E
  have hd1 := MainStatements.Tam.Z.one_le_dE E
  have hc := MainStatements.Tam.Z.log_consts
  rw [MainStatements.Tam.Z.massLev2_eq]
  set n := Module.finrank ℚ E with hn_def
  set f := fdeg E with hf_def
  have hnpos' : 0 < n := Module.finrank_pos
  have hf1 : 1 ≤ f := by omega
  have hnR : (n : ℝ) = 2 * f := by exact_mod_cast hn
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnpos : (0 : ℝ) < n := by rw [hnR]; linarith
  have hrpos : (0 : ℝ) < r := by linarith
  have hfpos : (0 : ℝ) < f := by linarith
  have hMpos : (0 : ℝ) < M := by linarith
  have hdpos : 0 < dE E := by linarith
  set X := dE E ^ ((1 : ℝ) / (n : ℝ)) with hX_def
  have hX1 : 1 ≤ X := Real.one_le_rpow hd1 (by positivity)
  have hXpos : 0 < X := by linarith
  have hlogX : Real.log X = (1 / (n : ℝ)) * Real.log (dE E) := Real.log_rpow hdpos _
  have hnX : (n : ℝ) * Real.log X = Real.log (dE E) := by
    rw [hlogX]
    field_simp
  set B : ℝ := 3 * ((n : ℝ) ^ 2 * (r : ℝ) ^ 4 * X ^ 2) with hB_def
  have hn1 : (1 : ℝ) ≤ n := by rw [hnR]; linarith
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have h2 : 1 ≤ (r : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have h3 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
    have h4 : 1 ≤ (n : ℝ) ^ 2 * (r : ℝ) ^ 4 * X ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    rw [hB_def]
    linarith
  have hBpos : 0 < B := by linarith
  have h15 : (1 : ℝ) ≤ 15 := by norm_num
  constructor
  · exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hMR) (one_le_pow₀ h15)) (one_le_pow₀ hB1)
  · have ha : (n : ℝ) ^ 2 ≠ 0 := (pow_pos hnpos 2).ne'
    have hb : (r : ℝ) ^ 4 ≠ 0 := (pow_pos hrpos 4).ne'
    have hx : X ^ 2 ≠ 0 := (pow_pos hXpos 2).ne'
    have hab : (n : ℝ) ^ 2 * (r : ℝ) ^ 4 ≠ 0 := mul_ne_zero ha hb
    have habx : (n : ℝ) ^ 2 * (r : ℝ) ^ 4 * X ^ 2 ≠ 0 := mul_ne_zero hab hx
    have hlogB : Real.log B = Real.log 3 + 2 * Real.log n + 4 * Real.log r + 2 * Real.log X := by
      rw [hB_def, Real.log_mul (by norm_num) habx, Real.log_mul hab hx, Real.log_mul ha hb,
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have hm1 : (M : ℝ) ^ (n * r ^ 2) ≠ 0 := (pow_pos hMpos _).ne'
    have hm2 : (15 : ℝ) ^ (n * r ^ 2) ≠ 0 := (pow_pos (by norm_num) _).ne'
    have hm3 : B ^ (3 * n * r ^ 2) ≠ 0 := (pow_pos hBpos _).ne'
    rw [Real.log_mul (mul_ne_zero hm1 hm2) hm3, Real.log_mul hm1 hm2, Real.log_pow, Real.log_pow,
      Real.log_pow, hlogB]
    have hlogn : Real.log n = Real.log 2 + Real.log f := by
      rw [hnR, Real.log_mul (by norm_num) hfpos.ne']
    have hlfr : Real.log ((f : ℝ) * r) = Real.log f + Real.log r :=
      Real.log_mul hfpos.ne' hrpos.ne'
    rw [hlfr] at hfr
    rw [hlogn]
    push_cast
    rw [hnR] at hnX ⊢
    have hlf : 0 ≤ Real.log f := Real.log_nonneg hfR
    have hK : 0 ≤ (f : ℝ) * r ^ 2 := by positivity
    have pa := mul_le_mul_of_nonneg_left hMl hK
    have pb := mul_le_mul_of_nonneg_left hc hK
    have pc := mul_le_mul_of_nonneg_left hfr hK
    have pd := mul_nonneg hK hlf
    have pe := mul_nonneg hK (by linarith : (0 : ℝ) ≤ L - 1)
    have pf := mul_nonneg hK (by linarith : (0 : ℝ) ≤ L)
    have ph : (r : ℝ) ^ 2 * (2 * f * Real.log X) ≤ (r : ℝ) ^ 2 * (4 * f * L) := by
      rw [hnX]
      exact mul_le_mul_of_nonneg_left hd (by positivity)
    nlinarith [pa, pb, pc, pd, pe, pf, ph]
end MainStatements.Tam
