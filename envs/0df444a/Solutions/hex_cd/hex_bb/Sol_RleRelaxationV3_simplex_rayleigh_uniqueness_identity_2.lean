-- Prove2me | solution 2 for RleRelaxationV3.simplex_rayleigh_uniqueness_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T07:05:04.661233+00:00
-- url     : https://prove2.me/submissions/b3a744e5-e178-43ee-b45c-eadd79a0d643

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_a6.hex_4b.Thm_RleRelaxationV3_int_cancel3_helper
import Theorems.hex_cf.hex_7d.Thm_RleRelaxationV3_int_cancel_pos_right
import Theorems.hex_59.hex_97.Thm_RleRelaxationV3_int_mul3_cross
import Theorems.hex_0e.hex_4e.Thm_RleRelaxationV3_int_mul3_cross23
import Theorems.hex_5c.hex_5b.Thm_RleRelaxationV3_int_mul3_cross31
import Theorems.hex_5c.hex_72.Thm_RleRelaxationV3_int_mul3_sq
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_ba.hex_2c.Thm_RleRelaxationV3_int_sum3_helper
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos
import Theorems.hex_b1.hex_47.Thm_RleRelaxationV3_qeq_25_102
import Theorems.hex_2d.hex_41.Thm_RleRelaxationV3_rayleigh_int_bound_and_unique

open RleRelaxationV3

theorem solution (p1 p2 p3 : Q)
    (hsum : qEq (qAdd (qAdd p1 p2) p3) ⟨25, 34, by decide⟩) :
    qLe ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) ∧
    (qEq ⟨225, 1156, by decide⟩ (simplexRayleighNum p1 p2 p3) →
      qEq p1 ⟨25, 102, by decide⟩ ∧ qEq p2 ⟨25, 102, by decide⟩ ∧ qEq p3 ⟨25, 102, by decide⟩) := by
  have hd1 := qDen_pos p1; have hd2 := qDen_pos p2; have hd3 := qDen_pos p3
  dsimp only [qEq, qAdd] at hsum
  simp only [Int.natCast_mul] at hsum
  have h34c : ((34 : Nat) : Int) = 34 := rfl
  simp only [h34c] at hsum
  let x1 : Int := p1.num * (p2.den : Int) * (p3.den : Int)
  let x2 : Int := p2.num * (p1.den : Int) * (p3.den : Int)
  let x3 : Int := p3.num * (p1.den : Int) * (p2.den : Int)
  let D : Int := (p1.den : Int) * (p2.den : Int) * (p3.den : Int)
  have hsumD : 34 * (x1 + x2 + x3) = 25 * D :=
    int_sum3_helper p1.num (p1.den : Int) p2.num (p2.den : Int) p3.num (p3.den : Int) hsum
  have h25c : ((25 : Nat) : Int) = 25 := rfl
  have hnum_eq :
      (simplexRayleighNum p1 p2 p3).num =
      25 * (x1 * x1 + x2 * x2 + x3 * x3) + 2 * (x1 * x2 + x2 * x3 + x3 * x1) := by
    dsimp only [simplexRayleighNum, x1, x2, x3]
    rw [int_mul3_sq p1.num (p2.den : Int) (p3.den : Int),
        int_mul3_sq p2.num (p1.den : Int) (p3.den : Int),
        int_mul3_sq p3.num (p1.den : Int) (p2.den : Int),
        int_mul3_cross p1.num p2.num (p1.den : Int) (p2.den : Int) (p3.den : Int),
        int_mul3_cross23 p2.num p3.num (p1.den : Int) (p2.den : Int) (p3.den : Int),
        int_mul3_cross31 p3.num p1.num (p1.den : Int) (p2.den : Int) (p3.den : Int)]
  have hden_eq : ((simplexRayleighNum p1 p2 p3).den : Int) = 25 * (D * D) := by
    dsimp only [simplexRayleighNum, D]
    simp only [Int.natCast_mul, h25c]
    rw [int_mul3_sq (p1.den : Int) (p2.den : Int) (p3.den : Int)]
  have ⟨hle, huniq⟩ := rayleigh_int_bound_and_unique x1 x2 x3 D
    (simplexRayleighNum p1 p2 p3).num ((simplexRayleighNum p1 p2 p3).den : Int) hsumD hnum_eq hden_eq
  constructor
  · dsimp only [qLe]
    have h1156 : ((1156 : Nat) : Int) = 1156 := rfl
    rw [h1156, Int.mul_comm (simplexRayleighNum p1 p2 p3).num 1156]
    exact hle
  · intro heq
    dsimp only [qEq] at heq
    have h1156 : ((1156 : Nat) : Int) = 1156 := rfl
    rw [h1156, Int.mul_comm (simplexRayleighNum p1 p2 p3).num 1156] at heq
    have ⟨hx1, hx2, hx3⟩ := huniq heq
    have hx2' : 102 * (p2.num * (p1.den : Int) * (p3.den : Int)) = 25 * ((p2.den : Int) * (p1.den : Int) * (p3.den : Int)) := by
      have : (p1.den : Int) * (p2.den : Int) * (p3.den : Int) = (p2.den : Int) * (p1.den : Int) * (p3.den : Int) := by
        rw [Int.mul_comm (p1.den : Int) (p2.den : Int)]
      rw [← this]; exact hx2
    have hx3' : 102 * (p3.num * (p1.den : Int) * (p2.den : Int)) = 25 * ((p3.den : Int) * (p1.den : Int) * (p2.den : Int)) := by
      have : (p1.den : Int) * (p2.den : Int) * (p3.den : Int) = (p3.den : Int) * (p1.den : Int) * (p2.den : Int) := by
        rw [Int.mul_comm ((p1.den : Int) * (p2.den : Int)) (p3.den : Int), Int.mul_assoc]
      rw [← this]; exact hx3
    have hp1 : 102 * p1.num - 25 * (p1.den : Int) = 0 :=
      int_cancel_pos_right _ ((p2.den : Int) * (p3.den : Int)) (int_mul_pos hd2 hd3)
        (int_cancel3_helper p1.num (p1.den : Int) (p2.den : Int) (p3.den : Int) hx1)
    have hp2 : 102 * p2.num - 25 * (p2.den : Int) = 0 :=
      int_cancel_pos_right _ ((p1.den : Int) * (p3.den : Int)) (int_mul_pos hd1 hd3)
        (int_cancel3_helper p2.num (p2.den : Int) (p1.den : Int) (p3.den : Int) hx2')
    have hp3 : 102 * p3.num - 25 * (p3.den : Int) = 0 :=
      int_cancel_pos_right _ ((p1.den : Int) * (p2.den : Int)) (int_mul_pos hd1 hd2)
        (int_cancel3_helper p3.num (p3.den : Int) (p1.den : Int) (p2.den : Int) hx3')
    exact ⟨qeq_25_102 p1 hp1, qeq_25_102 p2 hp2, qeq_25_102 p3 hp3⟩
