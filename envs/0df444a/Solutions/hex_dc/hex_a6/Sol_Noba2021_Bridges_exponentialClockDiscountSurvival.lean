-- Prove2me | solution 1 for Noba2021.Bridges.exponentialClockDiscountSurvival
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:27:23.001515+00:00
-- url     : https://prove2.me/submissions/a1c9f8c9-87d9-4a1e-93b2-ce0d5595ab0e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
import Mathlib
open MeasureTheory ProbabilityTheory Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q r : ℝ) (hr : 0 < r) (T : WithTop ℝ≥0) :
    (∫ s : ℝ, if T ≠ ⊤ ∧ ((T.untopD (0:ℝ≥0):ℝ≥0):ℝ) < s then disc q T else 0 ∂expMeasure r) =
      disc (q+r) T := by
  cases T with
  | top => simp [disc]
  | coe t =>
    have he : (fun s : ℝ => if (t:WithTop ℝ≥0) ≠ ⊤ ∧
        ((((t:WithTop ℝ≥0).untopD (0:ℝ≥0)):ℝ≥0):ℝ) < s then disc q (t:WithTop ℝ≥0) else 0) =
        (Ioi (t:ℝ)).indicator (fun _ => disc q (t:WithTop ℝ≥0)) := by
      funext s
      have ht : (t:WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
      simp only [WithTop.untopD_coe,indicator,mem_Ioi]
      apply ite_congr
      · exact propext ⟨And.right,fun h => ⟨ht,h⟩⟩
      · intro _; rfl
      · intro _; rfl
    rw [he,integral_indicator measurableSet_Ioi,integral_const,
      measureReal_def,Measure.restrict_apply_univ,
      AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real r t hr t.coe_nonneg,
      ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
    have ht : (t:WithTop ℝ≥0) ≠ ⊤ := WithTop.coe_ne_top
    simp only [disc,ht,if_false,WithTop.untopD_coe,← Real.exp_add]
    congr 1
    ring
