-- Prove2me | solution 1 for RleRelaxationV3.torus_region_v_ge_neg_1_5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:58:14.967145+00:00
-- url     : https://prove2.me/submissions/14bdcdd7-47f1-40fb-ba7a-321e1e5c034d

import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3
import Theorems.hex_c7.hex_65.Thm_RleRelaxationV3_int_mul_nn
import Theorems.hex_ef.hex_c8.Thm_RleRelaxationV3_int_mul_pos
import Theorems.hex_d2.hex_04.Thm_RleRelaxationV3_qDen_pos

open RleRelaxationV3

theorem solution (v : Q) (hv0 : qLe ⟨-1, 5, by decide⟩ v) (hv1 : qLe v qOne) :
    qLt ⟨2, 25, by decide⟩ (s2dPoly v) := by
  have hd := qDen_pos v
  have h0 : 0 ≤ 5 * v.num + (v.den : Int) := by dsimp only [qLe] at hv0; omega
  have h1 : 0 ≤ (v.den : Int) - v.num := by dsimp only [qLe, qOne] at hv1; omega
  have hp1 := int_mul_nn h0 h1
  have hp2 := int_mul_nn h0 (Int.le_of_lt hd)
  have hp3 : 0 < 7 * ((v.den : Int) * (v.den : Int)) := int_mul_pos (by omega) (int_mul_pos hd hd)
  have h3c : ((3 : Nat) : Int) = 3 := rfl
  have h25c : ((25 : Nat) : Int) = 25 := rfl
  dsimp only [qLt, s2dPoly]
  simp only [Int.natCast_mul, h3c, h25c]
  have hid :
      ((v.den : Int) * (v.den : Int) + 2 * v.num * (v.den : Int) - 2 * (v.num * v.num)) * 25 -
      2 * (3 * ((v.den : Int) * (v.den : Int))) =
      10 * ((5 * v.num + (v.den : Int)) * ((v.den : Int) - v.num)) +
      2 * ((5 * v.num + (v.den : Int)) * (v.den : Int)) +
      7 * ((v.den : Int) * (v.den : Int)) := by grind
  omega
