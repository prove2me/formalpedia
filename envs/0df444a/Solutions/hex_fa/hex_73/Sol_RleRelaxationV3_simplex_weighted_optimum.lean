-- Prove2me | solution 1 for RleRelaxationV3.simplex_weighted_optimum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:59:04.725823+00:00
-- url     : https://prove2.me/submissions/048d10d0-4621-43b0-9d30-f34823f59c04

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos
import Theorems.hex_28.hex_07.Thm_RleRelaxationV3_qLe_max_left
import Theorems.hex_2d.hex_7d.Thm_RleRelaxationV3_qLe_max_right
import Theorems.hex_a1.hex_ea.Thm_RleRelaxationV3_qLe_trans

open RleRelaxationV3

theorem solution (p0 Lam : Q)
    (hp0 : qLe qZero p0) (hp1 : qLe p0 qOne) (hLam : qLe ⟨27, 25, by decide⟩ Lam) :
    qLe ⟨9, 34, by decide⟩ (qMax p0 (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam)) := by
  have _ := hp0
  by_cases h : qLe ⟨9, 34, by decide⟩ p0
  · exact qLe_trans h (qLe_max_left _ _)
  · have hlt : 34 * p0.num < 9 * (p0.den : Int) := by dsimp only [qLe] at h; omega
    have h1mp : 0 ≤ (p0.den : Int) - p0.num := by dsimp only [qLe, qOne] at hp1; omega
    have hL : 27 * (Lam.den : Int) ≤ 25 * Lam.num := by dsimp only [qLe] at hLam; omega
    have hdL := qDen_pos Lam
    have h2 : qLe ⟨9, 34, by decide⟩ (qMul (qMul ⟨1, 3, by decide⟩ (qSub qOne p0)) Lam) := by
      have h1c : ((1 : Nat) : Int) = 1 := rfl
      have h3c : ((3 : Nat) : Int) = 3 := rfl
      dsimp only [qLe, qMul, qSub, qAdd, qNeg, qOne]
      simp only [Int.natCast_mul, h1c, h3c]
      have hstep1 : 27 * ((p0.den : Int) - p0.num) * (Lam.den : Int) ≤ 25 * ((p0.den : Int) - p0.num) * Lam.num := by
        have := Int.mul_le_mul_of_nonneg_left hL h1mp
        have he1 : ((p0.den : Int) - p0.num) * (27 * (Lam.den : Int)) = 27 * ((p0.den : Int) - p0.num) * (Lam.den : Int) := by grind
        have he2 : ((p0.den : Int) - p0.num) * (25 * Lam.num) = 25 * ((p0.den : Int) - p0.num) * Lam.num := by grind
        omega
      have hstep2 : 27 * (25 * (p0.den : Int)) ≤ 27 * (34 * ((p0.den : Int) - p0.num)) := by omega
      have hstep3 := Int.mul_le_mul_of_nonneg_right hstep2 (Int.le_of_lt hdL)
      have hstep4 := Int.mul_le_mul_of_nonneg_left hstep1 (by omega : (0 : Int) ≤ 34)
      have ha : 27 * (34 * ((p0.den : Int) - p0.num)) * (Lam.den : Int) = 34 * (27 * ((p0.den : Int) - p0.num) * (Lam.den : Int)) := by grind
      have hb : 34 * (25 * ((p0.den : Int) - p0.num) * Lam.num) = 25 * (1 * (1 * (p0.den : Int) + -p0.num * 1) * Lam.num * 34) := by grind
      have hc : 27 * (25 * (p0.den : Int)) * (Lam.den : Int) = 25 * (9 * (3 * (1 * (p0.den : Int)) * (Lam.den : Int))) := by grind
      omega
    exact qLe_trans h2 (qLe_max_right _ _)
