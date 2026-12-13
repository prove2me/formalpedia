-- Prove2me | solution 1 for HlibiciucLeahu2026.prop_5_2_local
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T18:10:27.870472+00:00
-- url     : https://prove2.me/submissions/3bf5df66-26d5-4e11-812e-186d2ef63793

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (D Dh ε η : ℝ) (hη : 0 < η) (hD : 4 * η ^ 2 ≤ D)
    (h : |Dh - D| ≤ 4 * ε) (hε : ε < η ^ 2) :
    |Real.sqrt (max Dh 0) / 2 - Real.sqrt D / 2| ≤
      ε / (η + Real.sqrt (η ^ 2 - ε)) := by
  have he : 0 ≤ ε := by linarith only [(abs_nonneg (Dh-D)).trans h]
  have hD0 : 0 ≤ D := (by positivity : 0 ≤ 4*η^2).trans hD
  have hDh : 4*(η^2-ε) ≤ Dh := by linarith only [(abs_le.mp h).1, hD]
  have hE : 0 ≤ η^2-ε := sub_nonneg.mpr hε.le
  have hDh0 : 0 ≤ Dh := (mul_nonneg (by norm_num) hE).trans hDh
  rw [max_eq_left hDh0]
  let a := Real.sqrt Dh
  let b := Real.sqrt D
  let c := Real.sqrt (η^2-ε)
  have ha : 2*c ≤ a := Real.le_sqrt_of_sq_le (by
    have hc : c^2 = η^2-ε := Real.sq_sqrt hE
    calc
      (2*c)^2 = 4*c^2 := by ring
      _ = 4*(η^2-ε) := by rw [hc]
      _ ≤ Dh := hDh)
  have hb : 2*η ≤ b := Real.le_sqrt_of_sq_le (by nlinarith only [hD])
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hb0 : 0 < a+b := by linarith only [ha,hb,hη,hc0]
  have hs : (a-b)*(a+b) = Dh-D := calc
    _ = a^2-b^2 := by ring
    _ = _ := by rw [show a^2 = Dh from Real.sq_sqrt hDh0, show b^2 = D from Real.sq_sqrt hD0]
  change |a/2-b/2| ≤ ε/(η+c)
  calc
    _ = |Dh-D|/(2*(a+b)) := by
      rw [← hs, abs_mul, abs_of_pos hb0, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
      field_simp
    _ ≤ (4*ε)/(2*(a+b)) := div_le_div_of_nonneg_right h (by positivity)
    _ ≤ (4*ε)/(4*(η+c)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith only [ha,hb]
    _ = _ := by field_simp [show η + c ≠ 0 from (add_pos_of_pos_of_nonneg hη hc0).ne'] <;> ring
