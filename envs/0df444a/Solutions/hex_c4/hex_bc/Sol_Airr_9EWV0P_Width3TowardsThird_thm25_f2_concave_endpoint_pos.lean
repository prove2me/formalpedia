-- Prove2me | solution 1 for Airr_9EWV0P.Width3TowardsThird.thm25_f2_concave_endpoint_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:28:33.685424+00:00
-- url     : https://prove2.me/submissions/2a1df403-2e5d-4baa-b19f-dd5f98f91193

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem solution (c0 M S B1 B2 B : Int)
    (h1 : B1 ≤ B) (h2 : B ≤ B2)
    (hF1 : 0 < c0 + 3 * M * B1 + 5 * B1 * (S - B1))
    (hF2 : 0 < c0 + 3 * M * B2 + 5 * B2 * (S - B2)) :
    0 < c0 + 3 * M * B + 5 * B * (S - B) := by
  by_cases heq : B1 = B2
  · have hBB1 : B = B1 := by omega
    rw [hBB1]; exact hF1
  · have hspan : 0 < B2 - B1 := by omega
    have hw1 : 0 ≤ B2 - B := by omega
    have hw2 : 0 ≤ B - B1 := by omega
    let F := fun x : Int => c0 + 3 * M * x + 5 * x * (S - x)
    have hcomb : 0 < (B2 - B) * F B1 + (B - B1) * F B2 := by
      by_cases hb1 : B = B1
      · have hzero : B - B1 = 0 := by omega
        have hpos : 0 < B2 - B := by omega
        rw [hzero, Int.zero_mul, Int.add_zero]
        exact Int.mul_pos hpos hF1
      · have hpos2 : 0 < B - B1 := by omega
        have hge : 0 ≤ (B2 - B) * F B1 := Int.mul_nonneg hw1 (Int.le_of_lt hF1)
        have hgt : 0 < (B - B1) * F B2 := Int.mul_pos hpos2 hF2
        omega
    have hl1 : ∀ x : Int, F x = c0 + (3 * M + 5 * S) * x - 5 * (x * x) := by
      intro x
      dsimp only [F]
      rw [Int.mul_sub, Int.add_mul, Int.mul_assoc 5 x S, Int.mul_comm x S, ← Int.mul_assoc 5 S x, Int.mul_assoc 5 x x]
      omega
    let L := 3 * M + 5 * S
    have hlin : (B2 - B1) * (c0 + L * B) - ((B2 - B) * (c0 + L * B1) + (B - B1) * (c0 + L * B2)) = 0 := by
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      rw [Int.sub_mul (B2) B1 c0, Int.sub_mul B2 B c0, Int.sub_mul B B1 c0]
      have ha : (B2 - B1) * (L * B) = L * (B2 * B - B1 * B) := by
        rw [← Int.mul_assoc, Int.mul_comm (B2 - B1) L, Int.mul_assoc, Int.sub_mul]
      have hb : (B2 - B) * (L * B1) = L * (B2 * B1 - B * B1) := by
        rw [← Int.mul_assoc, Int.mul_comm (B2 - B) L, Int.mul_assoc, Int.sub_mul]
      have hc : (B - B1) * (L * B2) = L * (B * B2 - B1 * B2) := by
        rw [← Int.mul_assoc, Int.mul_comm (B - B1) L, Int.mul_assoc, Int.sub_mul]
      rw [ha, hb, hc]
      have hzero : (B2 * B - B1 * B) - (B2 * B1 - B * B1 + (B * B2 - B1 * B2)) = 0 := by
        rw [Int.mul_comm B2 B, Int.mul_comm B2 B1, Int.mul_comm B1 B]; omega
      have hL0 : L * (B2 * B - B1 * B) - (L * (B2 * B1 - B * B1) + L * (B * B2 - B1 * B2)) = 0 := by
        rw [← Int.mul_add, ← Int.mul_sub, hzero, Int.mul_zero]
      omega
    have hquad : (B2 - B) * (B1 * B1) + (B - B1) * (B2 * B2) - (B2 - B1) * (B * B)
        = (B2 - B1) * (B - B1) * (B2 - B) := by
      have hR : (B2 - B1) * (B - B1) * (B2 - B)
          = B2 * (B1 * B1) - B * (B1 * B1) + B * (B2 * B2) - B1 * (B2 * B2)
            - B2 * (B * B) + B1 * (B * B) := by
        have step1 : (B2 - B1) * (B - B1) = B2 * B - B2 * B1 - B1 * B + B1 * B1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
        rw [step1, Int.mul_sub]
        rw [Int.add_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]
        have p1 : B2 * B * B2 = B * (B2 * B2) := by rw [Int.mul_comm B2 B, Int.mul_assoc]
        have p2 : B2 * B * B = B2 * (B * B) := Int.mul_assoc B2 B B
        have p3 : B2 * B1 * B2 = B1 * (B2 * B2) := by rw [Int.mul_comm B2 B1, Int.mul_assoc]
        have p4 : B2 * B1 * B = B1 * B * B2 := by
          rw [Int.mul_comm B2 B1, Int.mul_assoc, Int.mul_comm B2 B, ← Int.mul_assoc]
        have p5 : B1 * B * B = B1 * (B * B) := Int.mul_assoc B1 B B
        have p6 : B1 * B1 * B2 = B2 * (B1 * B1) := Int.mul_comm (B1 * B1) B2
        have p7 : B1 * B1 * B = B * (B1 * B1) := Int.mul_comm (B1 * B1) B
        rw [p1, p2, p3, p4, p5, p6, p7]; omega
      rw [Int.sub_mul B2 B, Int.sub_mul B B1, Int.sub_mul B2 B1, hR]; omega
    have hgap : (B2 - B1) * F B - ((B2 - B) * F B1 + (B - B1) * F B2)
        = 5 * ((B2 - B1) * (B - B1) * (B2 - B)) := by
      rw [hl1 B, hl1 B1, hl1 B2]
      change (B2 - B1) * (c0 + L * B - 5 * (B * B))
        - ((B2 - B) * (c0 + L * B1 - 5 * (B1 * B1)) + (B - B1) * (c0 + L * B2 - 5 * (B2 * B2)))
        = 5 * ((B2 - B1) * (B - B1) * (B2 - B))
      rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have q1 : (B2 - B1) * (5 * (B * B)) = 5 * ((B2 - B1) * (B * B)) := by
        rw [← Int.mul_assoc, Int.mul_comm (B2 - B1) 5, Int.mul_assoc]
      have q2 : (B2 - B) * (5 * (B1 * B1)) = 5 * ((B2 - B) * (B1 * B1)) := by
        rw [← Int.mul_assoc, Int.mul_comm (B2 - B) 5, Int.mul_assoc]
      have q3 : (B - B1) * (5 * (B2 * B2)) = 5 * ((B - B1) * (B2 * B2)) := by
        rw [← Int.mul_assoc, Int.mul_comm (B - B1) 5, Int.mul_assoc]
      rw [q1, q2, q3, ← hquad]; omega
    have hnn : 0 ≤ 5 * ((B2 - B1) * (B - B1) * (B2 - B)) :=
      Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hspan) hw2) hw1)
    have hFB_pos : 0 < (B2 - B1) * F B := by omega
    change 0 < F B
    by_cases hneg : F B ≤ 0
    · have hle : (B2 - B1) * F B ≤ 0 := by
        have hpos : 0 ≤ (B2 - B1) * (- F B) := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at hpos; omega
      omega
    · omega
