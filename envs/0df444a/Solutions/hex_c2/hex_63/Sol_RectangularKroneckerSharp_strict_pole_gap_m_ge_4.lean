-- Prove2me | solution 1 for RectangularKroneckerSharp.strict_pole_gap_m_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:58:14.225557+00:00
-- url     : https://prove2.me/submissions/6170bd3c-0cde-4a9c-aa54-b14f53892bbe

import Theorems.hex_69.hex_fd.Thm_RectangularKroneckerSharp_universal_pole_gap_cleared

open RectangularKroneckerSharp

theorem solution (m A B C dimV : Int) (hm : m ≥ 4)
    (hcs : 3 * dimV ≤ m * (A + B + C))
    (hnonscalar : A + B + C ≤ 3 * (m * m) - 2 * (m - 1)) :
    3 * ((m * (m * m) - 3 * (m * m) + 3) - (dimV - (A + B + C - 3))) ≥
    2 * ((m - 3) * (m - 1)) ∧ 2 * ((m - 3) * (m - 1)) ≥ 6 := by
  have hgap := universal_pole_gap_cleared m A B C dimV hcs
  have hdiff : 3 * (m * m) - (A + B + C) ≥ 2 * (m - 1) := by omega
  have hmul : (m - 3) * (3 * (m * m) - (A + B + C)) ≥ (m - 3) * (2 * (m - 1)) :=
    Int.mul_le_mul_of_nonneg_left hdiff (by omega)
  have hswap : (m - 3) * (2 * (m - 1)) = 2 * ((m - 3) * (m - 1)) := by
    rw [← Int.mul_assoc, Int.mul_comm (m - 3) 2, Int.mul_assoc]
  have hpos : (m - 3) * (m - 1) ≥ 3 := by
    have a1 : (m - 3) * (m - 1) ≥ 1 * (m - 1) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have a2 : 1 * (m - 1) ≥ 3 := by omega
    exact Int.le_trans a2 a1
  exact ⟨by omega, by omega⟩
