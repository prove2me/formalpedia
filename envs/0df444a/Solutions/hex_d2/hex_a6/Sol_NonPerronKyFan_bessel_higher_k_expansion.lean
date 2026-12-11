-- Prove2me | solution 1 for NonPerronKyFan.bessel_higher_k_expansion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:37:51.871931+00:00
-- url     : https://prove2.me/submissions/c5bb8b41-f40d-47cf-9481-5c9c31415d9b

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4

open NonPerronKyFan

theorem solution (k S0 V1 : Int) :
    ∀ (cs fs : List Int), cs.length = fs.length →
      residualSqList k S0 V1 cs fs
        = k * k * (cs.length : Int)
          - 2 * k * S0 * sumList cs
          - 2 * k * k * V1 * sumList fs
          + S0 * S0 * sumSqList cs
          + 2 * k * S0 * V1 * dotList cs fs
          + k * k * V1 * V1 * sumSqList fs
  | [], [], _ => by
      simp [residualSqList, sumList, sumSqList, dotList]
  | c :: cs, f :: fs, hlen => by
      have htail : cs.length = fs.length := Nat.succ.inj hlen
      have ih := solution k S0 V1 cs fs htail
      simp only [residualSqList, sumList, sumSqList, dotList, List.length_cons]
      rw [ih]
      have hterm :
          (k - S0 * c - k * V1 * f) * (k - S0 * c - k * V1 * f)
          = k * k - 2 * k * S0 * c - 2 * k * k * V1 * f
            + S0 * S0 * (c * c) + 2 * k * S0 * V1 * (c * f)
            + k * k * V1 * V1 * (f * f) := by
        let A := S0 * c
        let B := k * V1 * f
        have hexp : (k - A - B) * (k - A - B)
            = k * k - 2 * (k * A) - 2 * (k * B) + A * A + 2 * (A * B) + B * B := by
          rw [Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub,
              Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub,
              Int.mul_comm A k, Int.mul_comm B k, Int.mul_comm B A]; omega
        have hA1 : 2 * (k * A) = 2 * k * S0 * c := by
          change 2 * (k * (S0 * c)) = 2 * k * S0 * c
          rw [← Int.mul_assoc 2 k (S0 * c), ← Int.mul_assoc (2 * k) S0 c]
        have hB1 : 2 * (k * B) = 2 * k * k * V1 * f := by
          change 2 * (k * (k * V1 * f)) = 2 * k * k * V1 * f
          rw [← Int.mul_assoc 2 k (k * V1 * f), ← Int.mul_assoc (2 * k) (k * V1) f,
              ← Int.mul_assoc (2 * k) k V1]
        have hAA : A * A = S0 * S0 * (c * c) := by
          change (S0 * c) * (S0 * c) = S0 * S0 * (c * c)
          rw [Int.mul_assoc S0 c (S0 * c), ← Int.mul_assoc c S0 c, Int.mul_comm c S0,
              Int.mul_assoc S0 c c, ← Int.mul_assoc S0 S0 (c * c)]
        have hAB : 2 * (A * B) = 2 * k * S0 * V1 * (c * f) := by
          change 2 * ((S0 * c) * (k * V1 * f)) = 2 * k * S0 * V1 * (c * f)
          have t1 : (S0 * c) * (k * V1 * f) = k * S0 * V1 * (c * f) := by
            rw [Int.mul_assoc S0 c (k * V1 * f), ← Int.mul_assoc c (k * V1) f,
                Int.mul_comm c (k * V1), Int.mul_assoc (k * V1) c f,
                ← Int.mul_assoc S0 (k * V1) (c * f), ← Int.mul_assoc S0 k V1,
                Int.mul_comm S0 k]
          rw [t1, ← Int.mul_assoc 2 (k * S0 * V1) (c * f),
              ← Int.mul_assoc 2 (k * S0) V1, ← Int.mul_assoc 2 k S0]
        have hBB : B * B = k * k * V1 * V1 * (f * f) := by
          change (k * V1 * f) * (k * V1 * f) = k * k * V1 * V1 * (f * f)
          have t1 : (k * V1 * f) * (k * V1 * f) = ((k * V1) * (k * V1)) * (f * f) := by
            rw [Int.mul_assoc (k * V1) f (k * V1 * f), ← Int.mul_assoc f (k * V1) f,
                Int.mul_comm f (k * V1), Int.mul_assoc (k * V1) f f,
                ← Int.mul_assoc (k * V1) (k * V1) (f * f)]
          have t2 : (k * V1) * (k * V1) = k * k * V1 * V1 := by
            rw [Int.mul_assoc k V1 (k * V1), ← Int.mul_assoc V1 k V1, Int.mul_comm V1 k,
                ← Int.mul_assoc k (k * V1) V1, ← Int.mul_assoc k k V1]
          rw [t1, t2]
        change (k - A - B) * (k - A - B) = _
        rw [hexp, hA1, hB1, hAA, hAB, hBB]
      have hlenCast : ((cs.length + 1 : Nat) : Int) = (cs.length : Int) + 1 := by omega
      rw [hterm, hlenCast]
      have m1 := Int.mul_add (k * k) (cs.length : Int) 1
      have m2 := Int.mul_add (2 * k * S0) c (sumList cs)
      have m3 := Int.mul_add (2 * k * k * V1) f (sumList fs)
      have m4 := Int.mul_add (S0 * S0) (c * c) (sumSqList cs)
      have m5 := Int.mul_add (2 * k * S0 * V1) (c * f) (dotList cs fs)
      have m6 := Int.mul_add (k * k * V1 * V1) (f * f) (sumSqList fs)
      omega
  | [], _ :: _, hlen => by cases hlen
  | _ :: _, [], hlen => by cases hlen
