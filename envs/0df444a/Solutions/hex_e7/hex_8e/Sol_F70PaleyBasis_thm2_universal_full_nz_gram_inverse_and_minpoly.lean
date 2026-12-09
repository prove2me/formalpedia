-- Prove2me | solution 1 for F70PaleyBasis.thm2_universal_full_nz_gram_inverse_and_minpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:31:19.981533+00:00
-- url     : https://prove2.me/submissions/ef30d20b-49c1-4b1b-bcd5-8c97ab158495

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem solution (q : Int) :
    let m : Int := q * q - 1
    let G : BM := ⟨q, -1, 1⟩
    let Ginv : BM := ⟨q, q, -1⟩
    bmMul q m G Ginv = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q))) (bmSub G (bmI (q * q))) = ⟨0, 0, 0⟩ := by
  intro m G Ginv
  have h1 : bmMul q m G Ginv = bmI (q * q) := by
    simp only [bmMul, bmI, G, Ginv, m]
    congr 1
    · simp only [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
      omega
    · simp only [Int.sub_mul, Int.mul_add, Int.mul_neg, Int.one_mul, Int.mul_one]
      omega
  have h2 : bmMul q m (bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q))) (bmSub G (bmI (q * q))) = ⟨0, 0, 0⟩ := by
    have hstep : bmMul q m (bmSub G (bmI 1)) (bmSub G (bmI q)) = ⟨0, 0, q * (q - 1)⟩ := by
      simp only [bmMul, bmSub, bmI, G, m, Int.sub_zero, Int.sub_self, Int.mul_zero]
      congr 1
      · simp only [Int.mul_neg, Int.mul_one]; omega
      · simp only [Int.mul_add, Int.mul_sub, Int.mul_neg, Int.mul_one]
        omega
    rw [hstep]
    simp only [bmMul, bmSub, bmI, G, m, Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero, Int.mul_one]
    congr 1
    have hzero : (q - q * q) + (q - 1) * (-1) + (q * q - 1) = 0 := by omega
    let K : Int := q * (q - 1)
    change K * (q - q * q) + (q - 1) * (K * (-1)) + (q * q - 1) * K = 0
    calc K * (q - q * q) + (q - 1) * (K * (-1)) + (q * q - 1) * K
        = K * (q - q * q) + K * ((q - 1) * (-1)) + K * (q * q - 1) := by
          have ha : (q - 1) * (K * (-1)) = K * ((q - 1) * (-1)) := by
            rw [← Int.mul_assoc, Int.mul_comm (q - 1) K, Int.mul_assoc]
          have hb : (q * q - 1) * K = K * (q * q - 1) := Int.mul_comm _ _
          rw [ha, hb]
      _ = K * ((q - q * q) + (q - 1) * (-1) + (q * q - 1)) := by rw [Int.mul_add, Int.mul_add]
      _ = 0 := by rw [hzero, Int.mul_zero]
  exact ⟨h1, h2⟩
