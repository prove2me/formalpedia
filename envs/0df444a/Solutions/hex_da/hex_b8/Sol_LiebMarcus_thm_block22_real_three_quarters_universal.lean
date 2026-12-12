-- Prove2me | solution 1 for LiebMarcus.thm_block22_real_three_quarters_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:46:38.399856+00:00
-- url     : https://prove2.me/submissions/392312e9-78cd-405f-9308-755e89df8cc6

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (s c : Int) :
    let d := s * s + c * c
    let perAC := (d + c * c) * (d + c * c)
    let perH := 4 * ((s * s - c * c) * (s * s - c * c)) + 12 * (c * c) * (s * s)
    let b2 := 2 * (s * s)
    4 * (perH - perAC) = 3 * (b2 * b2) := by
  intro d perAC perH b2
  let S := s * s
  let C := c * c
  have h1 : (S + C + C) * (S + C + C) = S * S + 4 * (S * C) + 4 * (C * C) := by
    have e : S + C + C = S + 2 * C := by omega
    rw [e, Int.add_mul, Int.mul_add, Int.mul_add]
    have p1 : 2 * C * S = 2 * (S * C) := by rw [Int.mul_assoc, Int.mul_comm C S]
    have p2 : S * (2 * C) = 2 * (S * C) := Int.mul_left_comm S 2 C
    have p3 : 2 * C * (2 * C) = 4 * (C * C) := by
      rw [Int.mul_assoc 2 C (2 * C), Int.mul_left_comm C 2 C, ← Int.mul_assoc 2 2]; rfl
    omega
  have h2 : (S - C) * (S - C) = S * S - 2 * (S * C) + C * C := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm C S]; omega
  have h3 : 12 * C * S = 12 * (S * C) := by rw [Int.mul_assoc, Int.mul_comm C S]
  have h4 : (2 * S) * (2 * S) = 4 * (S * S) := by
    rw [Int.mul_assoc 2 S (2 * S), Int.mul_left_comm S 2 S, ← Int.mul_assoc 2 2]; rfl
  change 4 * (4 * ((S - C) * (S - C)) + 12 * C * S - (S + C + C) * (S + C + C)) =
      3 * ((2 * S) * (2 * S))
  omega
