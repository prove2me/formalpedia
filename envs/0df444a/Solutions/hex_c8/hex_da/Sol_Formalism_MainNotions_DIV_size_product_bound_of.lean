-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_product_bound_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:11:39.473767+00:00
-- url     : https://prove2.me/submissions/b4652553-5ec5-4cd6-abd1-c5f7612729c0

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
import Theorems.hex_e0.hex_69.Thm_Formalism_MainNotions_DIV_two_le_of_log_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (CP AP : ℝ)
    (hp2t : placeRankTwoOne.PP D L CP AP ≤ 2 * D.R.t) (hS : Formalism.MainNotions.SizesAt L)
    (hx4 : 4 ≤ L.sc.x) (hy : 3 ≤ L.sc.x ^ (L.sc.eps / 4)) :
    placeRankTwoOne.PP D L CP AP * (L.Sc + L.etaSz) ≤ L.sc.w'' D.R.n := by
  obtain ⟨-, -, -, -, -, hCond, hQD, -, -, -, -, -, -, hEta, -, -, hDel, hW, -⟩ := hS
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  set p : ℝ := placeRankTwoOne.PP D L CP AP with hp
  set y : ℝ := L.sc.x ^ (L.sc.eps / 4) with hyd
  have hLy : L.sc.L = y ^ 4 := by
    unfold Scale.L
    rw [hyd, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1; push_cast; ring
  have hy3 : (27 : ℝ) ≤ y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hy 3
    norm_num at this; exact this
  have hL27 : 27 * y ≤ L.sc.L := by
    rw [hLy, show y ^ 4 = y ^ 3 * y by ring]
    exact mul_le_mul_of_nonneg_right hy3 (by linarith)
  have hL81 : 81 ≤ L.sc.L := by linarith
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by
    unfold Scale.w'' Scale.b' Scale.a Scale.X' Scale.b; positivity
  have hb0 : 0 < L.sc.b := by unfold Scale.b; exact Real.exp_pos _
  have hlb : Real.log L.sc.b = L.sc.L := by unfold Scale.b; exact Real.log_exp _
  have hη0 := L.etaSz_pos
  have hS0 := L.Sc_pos
  have hk0 : (0 : ℝ) < D.R.k := by
    have : 0 < D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hkt : (D.R.k : ℝ) ≤ D.R.t := by
    have : D.R.k ≤ D.R.t := by have := D.R.rank_add_five_le; have := D.R.two_le_m; omega
    exact_mod_cast this
  have ht0 : (0 : ℝ) < D.R.t := by linarith

  have hA : p * L.etaSz ≤ L.sc.w'' D.R.n / 2 := by
    have h1 : p * L.etaSz ≤ 2 * D.R.t * L.etaSz := mul_le_mul_of_nonneg_right hp2t hη0.le
    have h2 := hEta.2.2.2.1
    have h3 : L.sc.w'' D.R.n / L.sc.x * L.sc.x = L.sc.w'' D.R.n := by field_simp
    have h4 : 0 ≤ L.sc.w'' D.R.n / L.sc.x := by positivity
    nlinarith

  have hDel0 : (0 : ℝ) < (D.s.Del : ℝ) := by
    have := L.Sc_eq
    by_contra hneg
    push Not at hneg
    have : L.Sc ≤ 0 := by rw [L.Sc_eq]; nlinarith
    linarith
  have hq2 := two_le_of_log_pos _ (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hQD.1)
  have hd2 := two_le_of_log_pos _ (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hQD.2.2.2.1)
  have hc1 : 1 ≤ Formalism.MainNotions.szCond L := by
    unfold Formalism.MainNotions.szCond
    have hq' : (2 : ℝ) ≤ D.host.q := by exact_mod_cast hq2
    have hd' : (2 : ℝ) ≤ D.host.d := by exact_mod_cast hd2
    have hn1 : (1 : ℝ) ≤ D.R.n := by
      have : 1 ≤ D.R.n := D.R.ord_pos
      exact_mod_cast this
    have : (1 : ℝ) ≤ (D.host.QS : ℝ) := by exact_mod_cast D.host.QS_pos
    have : (1 : ℝ) ≤ (D.host.QS : ℝ) * D.host.q := by nlinarith
    nlinarith
  have hlt : Real.log D.R.t ≤ L.sc.L / 300 := by
    have h1 : (D.R.t : ℝ) ^ 150 ≤ Real.sqrt L.sc.b :=
      le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hc1)) hCond
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_sqrt hb0.le, hlb] at h2
    push_cast at h2
    linarith
  have hlk : Real.log D.R.k ≤ L.sc.L / 300 := (Real.log_le_log hk0 hkt).trans hlt
  have hlD : Real.log (D.s.Del : ℝ) ≤ y / 2 := hDel.2.2.1
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hB : 16 * (D.R.t : ℝ) * D.R.k * (D.s.Del : ℝ) ≤ L.sc.w'' D.R.n := by
    refine le_trans ?_ hW
    have hpos : 0 < 16 * (D.R.t : ℝ) * D.R.k * (D.s.Del : ℝ) := by positivity
    rw [← Real.log_le_log_iff hpos (Real.sqrt_pos.2 hb0), Real.log_sqrt hb0.le, hlb,
      Real.log_mul (by positivity) hDel0.ne', Real.log_mul (by positivity) hk0.ne',
      Real.log_mul (by norm_num) ht0.ne', h16]
    have := Real.log_two_lt_d9
    linarith
  have hBS : p * L.Sc ≤ L.sc.w'' D.R.n / 2 := by
    have h1 : p * L.Sc ≤ 2 * D.R.t * L.Sc := mul_le_mul_of_nonneg_right hp2t hS0.le
    have h2 : 2 * (D.R.t : ℝ) * L.Sc = (16 * (D.R.t : ℝ) * D.R.k * (D.s.Del : ℝ)) / 2 := by
      rw [L.Sc_eq]; ring
    linarith
  have : p * (L.Sc + L.etaSz) = p * L.Sc + p * L.etaSz := by ring
  linarith
end Formalism.MainNotions.DIV
