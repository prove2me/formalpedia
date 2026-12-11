-- Prove2me | solution 1 for YoungMultichainReciprocity.m3Poly_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:49:31.955209+00:00
-- url     : https://prove2.me/submissions/beb1e2ad-8ae2-4dda-99a7-5dbdcb191326

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84

open YoungMultichainReciprocity

theorem solution (n q : Int) :
    m3Poly n (q + 1) - m3Poly n q = twelveCountM3 n (q + 1) := by
  -- Both sides are polynomials of degree 2 in n and degree 4 in q; expand term-by-term!
  unfold m3Poly twelveCountM3
  have hq2 : (q + 1) * (q + 1) = q * q + 2 * q + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have hq3 : (q + 1) * (q + 1) * (q + 1) = q * q * q + 3 * (q * q) + 3 * q + 1 := by
    rw [hq2, Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
    have e1 : q * q * q = q * q * q := rfl
    have e2 : 2 * q * q = 2 * (q * q) := Int.mul_assoc 2 q q
    rw [e2]; omega
  have hq4 : (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      q * q * q * q + 4 * (q * q * q) + 6 * (q * q) + 4 * q + 1 := by
    rw [hq3]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have e1 : 3 * (q * q) * q = 3 * (q * q * q) := by ac_rfl
    have e2 : 3 * q * q = 3 * (q * q) := Int.mul_assoc 3 q q
    rw [e1, e2]; omega
  have hq5 : (q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) =
      q * q * q * q * q + 5 * (q * q * q * q) + 10 * (q * q * q) + 10 * (q * q) + 5 * q + 1 := by
    rw [hq4]
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have e1 : 4 * (q * q * q) * q = 4 * (q * q * q * q) := by ac_rfl
    have e2 : 6 * (q * q) * q = 6 * (q * q * q) := by ac_rfl
    have e3 : 4 * q * q = 4 * (q * q) := Int.mul_assoc 4 q q
    rw [e1, e2, e3]; omega
  have hA : ((q + 1) * (q + 1) * (q + 1) + 6 * (q + 1) * (q + 1) + 11 * (q + 1)) -
      (q * q * q + 6 * q * q + 11 * q) = 3 * (q * q) + 15 * q + 18 := by
    have a6 : 6 * (q + 1) * (q + 1) = 6 * ((q + 1) * (q + 1)) := Int.mul_assoc 6 (q + 1) (q + 1)
    have a6' : 6 * q * q = 6 * (q * q) := Int.mul_assoc 6 q q
    rw [hq3, a6, hq2, a6']; omega
  have hB : (2 * (q + 1) * (q + 1) * (q + 1) * (q + 1) + 9 * (q + 1) * (q + 1) * (q + 1) +
        4 * (q + 1) * (q + 1) - 21 * (q + 1)) -
      (2 * q * q * q * q + 9 * q * q * q + 4 * q * q - 21 * q) =
      8 * (q * q * q) + 39 * (q * q) + 43 * q - 6 := by
    have b2 : 2 * (q + 1) * (q + 1) * (q + 1) * (q + 1) = 2 * ((q + 1) * (q + 1) * (q + 1) * (q + 1)) := by ac_rfl
    have b9 : 9 * (q + 1) * (q + 1) * (q + 1) = 9 * ((q + 1) * (q + 1) * (q + 1)) := by ac_rfl
    have b4 : 4 * (q + 1) * (q + 1) = 4 * ((q + 1) * (q + 1)) := by ac_rfl
    have b2' : 2 * q * q * q * q = 2 * (q * q * q * q) := by ac_rfl
    have b9' : 9 * q * q * q = 9 * (q * q * q) := by ac_rfl
    have b4' : 4 * q * q = 4 * (q * q) := by ac_rfl
    rw [b2, b9, b4, b2', b9', b4', hq4, hq3, hq2]; omega
  have hC : ((q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) +
        3 * (q + 1) * (q + 1) * (q + 1) * (q + 1) - 5 * (q + 1) * (q + 1) * (q + 1) -
        15 * (q + 1) * (q + 1) + 4 * (q + 1)) -
      (q * q * q * q * q + 3 * q * q * q * q - 5 * q * q * q - 15 * q * q + 4 * q) =
      5 * (q * q * q * q) + 22 * (q * q * q) + 13 * (q * q) - 28 * q - 12 := by
    have c3 : 3 * (q + 1) * (q + 1) * (q + 1) * (q + 1) = 3 * ((q + 1) * (q + 1) * (q + 1) * (q + 1)) := by ac_rfl
    have c5 : 5 * (q + 1) * (q + 1) * (q + 1) = 5 * ((q + 1) * (q + 1) * (q + 1)) := by ac_rfl
    have c15 : 15 * (q + 1) * (q + 1) = 15 * ((q + 1) * (q + 1)) := by ac_rfl
    have c3' : 3 * q * q * q * q = 3 * (q * q * q * q) := by ac_rfl
    have c5' : 5 * q * q * q = 5 * (q * q * q) := by ac_rfl
    have c15' : 15 * q * q = 15 * (q * q) := by ac_rfl
    rw [c3, c5, c15, c3', c5', c15', hq5, hq4, hq3, hq2]; omega
  -- Rewrite LHS using hA, hB, hC
  have hLHS :
      (((q + 1) * (q + 1) * (q + 1) + 6 * (q + 1) * (q + 1) + 11 * (q + 1)) * (n * n)
        - (2 * (q + 1) * (q + 1) * (q + 1) * (q + 1) + 9 * (q + 1) * (q + 1) * (q + 1) +
            4 * (q + 1) * (q + 1) - 21 * (q + 1)) * n
        + ((q + 1) * (q + 1) * (q + 1) * (q + 1) * (q + 1) +
            3 * (q + 1) * (q + 1) * (q + 1) * (q + 1) - 5 * (q + 1) * (q + 1) * (q + 1) -
            15 * (q + 1) * (q + 1) + 4 * (q + 1))) -
      ((q * q * q + 6 * q * q + 11 * q) * (n * n)
        - (2 * q * q * q * q + 9 * q * q * q + 4 * q * q - 21 * q) * n
        + (q * q * q * q * q + 3 * q * q * q * q - 5 * q * q * q - 15 * q * q + 4 * q)) =
      (3 * (q * q) + 15 * q + 18) * (n * n) -
      (8 * (q * q * q) + 39 * (q * q) + 43 * q - 6) * n +
      (5 * (q * q * q * q) + 22 * (q * q * q) + 13 * (q * q) - 28 * q - 12) := by
    have sub3 : ∀ a1 b1 c1 a2 b2 c2 : Int,
        (a1 * (n * n) - b1 * n + c1) - (a2 * (n * n) - b2 * n + c2) =
          (a1 - a2) * (n * n) - (b1 - b2) * n + (c1 - c2) := by
      intro a1 b1 c1 a2 b2 c2
      rw [Int.sub_mul, Int.sub_mul]; omega
    rw [sub3, hA, hB, hC]
  -- Expand RHS: (n - (q + 1) + 2) * (q + 1 + 2) * (q + 1 + 1) * (3*n + 3 - 5*(q + 1))
  have hRHS :
      (n - (q + 1) + 2) * (q + 1 + 2) * (q + 1 + 1) * (3 * n + 3 - 5 * (q + 1)) =
      (3 * (q * q) + 15 * q + 18) * (n * n) -
      (8 * (q * q * q) + 39 * (q * q) + 43 * q - 6) * n +
      (5 * (q * q * q * q) + 22 * (q * q * q) + 13 * (q * q) - 28 * q - 12) := by
    have hf1 : (q + 1 + 2) * (q + 1 + 1) = q * q + 5 * q + 6 := by
      have ha : q + 1 + 2 = q + 3 := by omega
      have hb : q + 1 + 1 = q + 2 := by omega
      rw [ha, hb, Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have hf2 : (n - (q + 1) + 2) * (3 * n + 3 - 5 * (q + 1)) =
        3 * (n * n) - (8 * q - 1) * n + (5 * (q * q) - 3 * q - 2) := by
      have ha : n - (q + 1) + 2 = n + (1 - q) := by omega
      have hb : 3 * n + 3 - 5 * (q + 1) = 3 * n + (-5 * q - 2) := by omega
      rw [ha, hb, Int.add_mul, Int.mul_add, Int.mul_add]
      have t1 : n * (3 * n) = 3 * (n * n) := by ac_rfl
      have t2 : n * (-5 * q - 2) = (-5 * q - 2) * n := Int.mul_comm _ _
      have t3 : (1 - q) * (3 * n) = (3 - 3 * q) * n := by
        rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
        have : q * (3 * n) = (3 * q) * n := by ac_rfl
        rw [this]
      have t4 : (1 - q) * (-5 * q - 2) = 5 * (q * q) - 3 * q - 2 := by
        rw [Int.sub_mul, Int.one_mul, Int.mul_sub]
        have : q * (-5 * q) = -(5 * (q * q)) := by
          have h5 : (-5 : Int) * q = -(5 * q) := by omega
          rw [h5, Int.mul_neg]
          have hq5' : q * (5 * q) = 5 * (q * q) := by ac_rfl
          rw [hq5']
        rw [this]; omega
      rw [t1, t2, t3, t4]
      have t5 : (-5 * q - 2) * n + (3 - 3 * q) * n = -((8 * q - 1) * n) := by
        rw [← Int.add_mul, ← Int.neg_mul]; congr 1; omega
      omega
    have hreord : (n - (q + 1) + 2) * (q + 1 + 2) * (q + 1 + 1) * (3 * n + 3 - 5 * (q + 1)) =
        ((q + 1 + 2) * (q + 1 + 1)) * ((n - (q + 1) + 2) * (3 * n + 3 - 5 * (q + 1))) := by ac_rfl
    rw [hreord, hf1, hf2]
    rw [Int.mul_add, Int.mul_sub]
    have g1 : (q * q + 5 * q + 6) * (3 * (n * n)) = (3 * (q * q) + 15 * q + 18) * (n * n) := by
      rw [← Int.mul_assoc]; congr 1
      rw [Int.add_mul, Int.add_mul]
      have a1 : q * q * 3 = 3 * (q * q) := Int.mul_comm _ _
      rw [a1]; omega
    have g2 : (q * q + 5 * q + 6) * ((8 * q - 1) * n) = (8 * (q * q * q) + 39 * (q * q) + 43 * q - 6) * n := by
      rw [← Int.mul_assoc]; congr 1
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one, Int.mul_one]
      have a1 : q * q * (8 * q) = 8 * (q * q * q) := by ac_rfl
      have a2 : 5 * q * (8 * q) = 40 * (q * q) := by
        have : (5 : Int) * 8 = 40 := rfl
        calc 5 * q * (8 * q) = (5 * 8) * (q * q) := by ac_rfl
          _ = 40 * (q * q) := by rw [this]
      rw [a1, a2]; omega
    have g3 : (q * q + 5 * q + 6) * (5 * (q * q) - 3 * q - 2) =
        5 * (q * q * q * q) + 22 * (q * q * q) + 13 * (q * q) - 28 * q - 12 := by
      rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have a1 : q * q * (5 * (q * q)) = 5 * (q * q * q * q) := by ac_rfl
      have a2 : q * q * (3 * q) = 3 * (q * q * q) := by ac_rfl
      have a3 : 5 * q * (5 * (q * q)) = 25 * (q * q * q) := by
        have : (5 : Int) * 5 = 25 := rfl
        calc 5 * q * (5 * (q * q)) = (5 * 5) * (q * q * q) := by ac_rfl
          _ = 25 * (q * q * q) := by rw [this]
      have a4 : 5 * q * (3 * q) = 15 * (q * q) := by
        have : (5 : Int) * 3 = 15 := rfl
        calc 5 * q * (3 * q) = (5 * 3) * (q * q) := by ac_rfl
          _ = 15 * (q * q) := by rw [this]
      have a5 : 6 * (5 * (q * q)) = 30 * (q * q) := by
        have : (6 : Int) * 5 = 30 := rfl
        calc 6 * (5 * (q * q)) = (6 * 5) * (q * q) := by ac_rfl
          _ = 30 * (q * q) := by rw [this]
      rw [a1, a2, a3, a4, a5]; omega
    rw [g1, g2, g3]
  rw [hLHS, hRHS]
