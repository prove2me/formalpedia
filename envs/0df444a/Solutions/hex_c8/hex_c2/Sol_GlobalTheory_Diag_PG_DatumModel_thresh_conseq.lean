-- Prove2me | solution 1 for GlobalTheory.Diag.PG.DatumModel.thresh_conseq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:40:25.109491+00:00
-- url     : https://prove2.me/submissions/178a1905-f07f-4c29-98ce-a337d8bab3b6

import Mathlib
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_6f.hex_03.Def_Formalism_LocalRingCardinality_SpanPowerMembership_RankRecordRowDimensionZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_23.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SmallHostRootDiscriminantLe
import Definitions.hex_12.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OneScaleDatumRelabelRec
import Definitions.hex_c6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InhabitedAtLargeScale
import Definitions.hex_86.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CosetExpUnique
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_a7.Thm_GlobalTheory_Hk_LFamPos_positivity
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.DatumModel
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField GlobalTheory.Diag.PG.Inhab
namespace GlobalTheory.Diag.PG.DatumModel
theorem _root_.solution {D : D7} {x eps eta : ℝ} (he : 0 < eta) (T : Thresholds D x eps eta) (hD : 0 ≤ (D.s.Del : ℝ)) :
    (D.R.k : ℝ) * x ^ ((11 : ℝ) / 2) ≤ Real.exp (x ^ (eps / 3)) ∧ 2 * x ^ ((11 : ℝ) / 2) ≤ aC x eps ∧
      2 * bpC x eps ≤ bx x eps ∧ 4 * bpC x eps ≤ aC x eps ∧ 2 * aC x eps ≤ bx x eps ^ 2 ∧
      (D.R.N D.R.m : ℝ) + 4 * (4 * (D.R.k : ℝ) * (D.s.Del : ℝ)) + 1 ≤ bpC x eps / x ∧ 0 < eps := by
  obtain ⟨hx, -, -, h3, h4, -, h6⟩ := T
  have hk := D.R.m_add_three_le_k
  have hm := D.R.two_le_m
  have k5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 5 ≤ D.R.k)
  have N5 : (5 : ℝ) ≤ D.R.N D.R.m := by exact_mod_cast (by unfold Ranks.N; omega : 5 ≤ D.R.N D.R.m)
  have f1 : (1 : ℝ) ≤ D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  have hY : 1 ≤ x ^ ((11 : ℝ) / 2) := Real.one_le_rpow hx.le (by norm_num)
  have hb : 0 < bx x eps := Real.exp_pos _
  have hX : 0 < Real.exp (x ^ (eps / 3)) := Real.exp_pos _
  have hpos : 0 < eps := by
    by_contra hc
    have c1 : x ^ (eps / 3) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith [not_lt.1 hc])
    have c2 := (Real.exp_le_exp.2 c1).trans Real.exp_one_lt_d9.le
    have kN : 25 ≤ (D.R.k : ℝ) * D.R.N D.R.m := by nlinarith
    nlinarith
  unfold bpC aC
  generalize x ^ ((11 : ℝ) / 2) = Y at *
  have kN : 25 ≤ (D.R.k : ℝ) * D.R.N D.R.m := by nlinarith
  have a1 : 25 * Y ≤ Real.exp (x ^ (eps / 3)) := by nlinarith
  have a2 : (25 : ℝ) ≤ 4 * (D.R.k : ℝ) * (D.s.Del : ℝ) + eta + D.R.f * (D.R.N D.R.m : ℝ) ^ 2 := by
    have : 0 ≤ 4 * (D.R.k : ℝ) * (D.s.Del : ℝ) := by positivity
    nlinarith
  have a3 : 25 * Y ≤ bx x eps := by
    have : Y ≤ Y ^ 3 := le_self_pow₀ hY (by norm_num)
    refine le_trans ?_ h4
    calc 25 * Y ≤ 25 ^ 2 * Y ^ 3 := by nlinarith
      _ ≤ _ := by gcongr
  have hS : 0 ≤ 4 * (D.R.k : ℝ) * (D.s.Del : ℝ) := by positivity
  generalize 4 * (D.R.k : ℝ) * (D.s.Del : ℝ) = S at *
  generalize bx x eps = b at *
  generalize Real.exp (x ^ (eps / 3)) = X at *
  refine ⟨?_, by nlinarith, ?_, ?_, by nlinarith, ?_, hpos⟩
  · refine le_trans ?_ h3
    rw [mul_assoc]; gcongr; nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hX]; nlinarith
  · rw [← mul_div_assoc, div_le_iff₀ hX]
    have : 0 < Y * b := by positivity
    nlinarith
  · rw [le_div_iff₀ (by linarith), le_div_iff₀ hX]; nlinarith
end GlobalTheory.Diag.PG.DatumModel
