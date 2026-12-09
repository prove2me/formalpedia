-- Prove2me | solution 1 for Projective2DesignKyFan.bessel_higher_k_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:30:53.071388+00:00
-- url     : https://prove2.me/submissions/ff987510-5b93-4cfc-ad9f-4e6ccc45de61

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem solution (k S0 V1 : Int) :
    ∀ cs fs : List Int, cs.length = fs.length →
      residualSqList k S0 V1 cs fs =
        k * k * (cs.length : Int)
        - 2 * k * S0 * sumList cs
        - 2 * k * k * V1 * sumList fs
        + S0 * S0 * sumSqList cs
        + 2 * k * S0 * V1 * dotList cs fs
        + k * k * V1 * V1 * sumSqList fs
  | [], [], _ => by
      simp [residualSqList, sumList, sumSqList, dotList]
  | c :: cs, f :: fs, hlen => by
      have hlen' : cs.length = fs.length := Nat.succ.inj hlen
      have ih := solution k S0 V1 cs fs hlen'
      unfold residualSqList sumList sumSqList dotList
      have hlen_int : ((c :: cs).length : Int) = 1 + (cs.length : Int) := by
        simp [List.length]; omega
      rw [hlen_int, ih]
      have hexp :
          (k - S0 * c - k * V1 * f) * (k - S0 * c - k * V1 * f) =
            k * k - 2 * k * S0 * c - 2 * k * k * V1 * f
            + S0 * S0 * (c * c) + 2 * k * S0 * V1 * (c * f)
            + k * k * V1 * V1 * (f * f) := by
        let p := S0 * c
        let q := k * V1 * f
        have t1 : (k - p - q) * (k - p - q)
            = k * k - 2 * (k * p) - 2 * (k * q) + p * p + 2 * (p * q) + q * q := by
          have a1 := Int.sub_mul (k - p) q (k - p - q)
          have a2 := Int.mul_sub (k - p) (k - p) q
          have a3 := Int.sub_mul k p (k - p)
          have a4 := Int.mul_sub k k p
          have a5 := Int.mul_sub p k p
          have a6 := Int.mul_sub q (k - p) q
          have a7 := Int.mul_sub q k p
          have a8 := Int.sub_mul k p q
          have c1 : p * k = k * p := Int.mul_comm p k
          have c2 : q * k = k * q := Int.mul_comm q k
          have c3 : q * p = p * q := Int.mul_comm q p
          omega
        have d1 : 2 * (k * p) = 2 * k * S0 * c := by
          dsimp [p]; rw [← Int.mul_assoc 2 k (S0 * c), ← Int.mul_assoc (2 * k) S0 c]
        have d2 : 2 * (k * q) = 2 * k * k * V1 * f := by
          dsimp [q]; rw [← Int.mul_assoc 2 k _, ← Int.mul_assoc (2 * k) (k * V1) f, ← Int.mul_assoc (2 * k) k V1]
        have d3 : p * p = S0 * S0 * (c * c) := by
          dsimp [p]; rw [Int.mul_assoc S0 c (S0 * c), Int.mul_left_comm c S0 c, ← Int.mul_assoc S0 S0 (c * c)]
        have d4 : 2 * (p * q) = 2 * k * S0 * V1 * (c * f) := by
          dsimp [p, q]
          rw [Int.mul_assoc S0 c (k * V1 * f), Int.mul_left_comm c (k * V1) f,
              ← Int.mul_assoc S0 (k * V1) (c * f), Int.mul_left_comm S0 k V1,
              ← Int.mul_assoc 2 (k * (S0 * V1)) (c * f),
              ← Int.mul_assoc 2 k (S0 * V1), ← Int.mul_assoc (2 * k) S0 V1]
        have d5 : q * q = k * k * V1 * V1 * (f * f) := by
          dsimp [q]
          rw [Int.mul_assoc (k * V1) f (k * V1 * f), Int.mul_left_comm f (k * V1) f,
              ← Int.mul_assoc (k * V1) (k * V1) (f * f),
              Int.mul_assoc k V1 (k * V1), Int.mul_left_comm V1 k V1,
              ← Int.mul_assoc k k (V1 * V1), ← Int.mul_assoc (k * k) V1 V1]
        rw [d1, d2, d3, d4, d5] at t1
        exact t1
      have m1 := Int.mul_add (k * k) 1 (cs.length : Int)
      have m2 := Int.mul_add (2 * k * S0) c (sumList cs)
      have m3 := Int.mul_add (2 * k * k * V1) f (sumList fs)
      have m4 := Int.mul_add (S0 * S0) (c * c) (sumSqList cs)
      have m5 := Int.mul_add (2 * k * S0 * V1) (c * f) (dotList cs fs)
      have m6 := Int.mul_add (k * k * V1 * V1) (f * f) (sumSqList fs)
      omega
  | [], _ :: _, hlen => by cases hlen
  | _ :: _, [], hlen => by cases hlen
