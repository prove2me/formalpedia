-- Prove2me | solution 1 for TwistedTorusOddEven.thm2_pow2_chebSeq_mod_q
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:14:40.663288+00:00
-- url     : https://prove2.me/submissions/3072e4b6-abc1-47b8-9168-2be910b8fbc4

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem solution (p x1 : Int) (hx1_base : (2 * p + 1) ∣ (2 * x1 - 1)) :
    ∀ s : Nat, (2 * p + 1) ∣ ((2 : Int) ^ s * chebSeq p x1 s - 1) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 =>
      refine ⟨0, by simp [chebSeq]⟩
    | 1 =>
      simpa [chebSeq] using hx1_base
    | k + 2 =>
      rcases ih (k + 1) (by omega) with ⟨c1, hc1⟩
      rcases ih k (by omega) with ⟨c0, hc0⟩
      let q : Int := 2 * p + 1
      have hx1 : (2 : Int) ^ (k + 1) * chebSeq p x1 (k + 1) = q * c1 + 1 := by
        change (2 : Int) ^ (k + 1) * chebSeq p x1 (k + 1) - 1 = q * c1 at hc1
        omega
      have hx0 : (2 : Int) ^ k * chebSeq p x1 k = q * c0 + 1 := by
        change (2 : Int) ^ k * chebSeq p x1 k - 1 = q * c0 at hc0
        omega
      have hstep :
          (2 : Int) ^ (k + 2) * chebSeq p x1 (k + 2) =
          (6 * q + 2) * ((2 : Int) ^ (k + 1) * chebSeq p x1 (k + 1)) -
          (q - 1) * (q - 1) * ((2 : Int) ^ k * chebSeq p x1 k) := by
        simp only [chebSeq, q]
        have hp2 : (2 : Int) ^ (k + 2) = 2 * (2 : Int) ^ (k + 1) := by
          rw [Int.pow_succ, Int.mul_comm]
        have hp1 : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by
          rw [Int.pow_succ, Int.mul_comm]
        rw [hp2, Int.mul_sub]
        congr 1
        · have h6 : 2 * (6 * p + 4) = 6 * (2 * p + 1) + 2 := by omega
          rw [← h6]
          calc
            2 * (2 : Int) ^ (k + 1) * ((6 * p + 4) * chebSeq p x1 (k + 1))
                = 2 * ((6 * p + 4) * ((2 : Int) ^ (k + 1) * chebSeq p x1 (k + 1))) := by
                  rw [Int.mul_assoc 2, ← Int.mul_assoc ((2 : Int) ^ (k + 1)),
                      Int.mul_comm ((2 : Int) ^ (k + 1)) (6 * p + 4), Int.mul_assoc (6 * p + 4)]
            _ = (2 * (6 * p + 4)) * ((2 : Int) ^ (k + 1) * chebSeq p x1 (k + 1)) := by
                  rw [← Int.mul_assoc]
        · have h2p : 2 * p + 1 - 1 = 2 * p := by omega
          rw [h2p, hp1]
          have h4p : (2 * p) * (2 * p) = 4 * (p * p) := by
            calc (2 * p) * (2 * p) = 2 * (2 * (p * p)) := by
                  rw [Int.mul_assoc 2 p (2 * p), Int.mul_comm p (2 * p), Int.mul_assoc 2 p p]
              _ = 4 * (p * p) := by rw [← Int.mul_assoc]; rfl
          rw [h4p]
          have h4pow : 2 * (2 * (2 : Int) ^ k) = 4 * (2 : Int) ^ k := by
            rw [← Int.mul_assoc]; rfl
          rw [h4pow]
          calc
            4 * (2 : Int) ^ k * (p * p * chebSeq p x1 k)
                = 4 * ((p * p) * ((2 : Int) ^ k * chebSeq p x1 k)) := by
                  rw [Int.mul_assoc 4, ← Int.mul_assoc ((2 : Int) ^ k),
                      Int.mul_comm ((2 : Int) ^ k) (p * p), Int.mul_assoc (p * p)]
            _ = 4 * (p * p) * ((2 : Int) ^ k * chebSeq p x1 k) := by
                  rw [← Int.mul_assoc]
      have he1 : (6 * q + 2) * (q * c1 + 1) = q * (6 * (q * c1 + 1) + 2 * c1) + 2 := by
        rw [Int.add_mul, Int.mul_add 2, Int.mul_add q]
        have t1 : 6 * q * (q * c1 + 1) = q * (6 * (q * c1 + 1)) := by
          rw [Int.mul_comm 6 q, Int.mul_assoc q 6]
        have t2 : 2 * (q * c1) = q * (2 * c1) := by
          rw [← Int.mul_assoc 2 q c1, Int.mul_comm 2 q, Int.mul_assoc q 2 c1]
        rw [t1, t2]
        omega
      have he2 : (q - 1) * (q - 1) * (q * c0 + 1) = q * ((q - 2) * (q * c0 + 1) + c0) + 1 := by
        have hsq : (q - 1) * (q - 1) = q * (q - 2) + 1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
          omega
        rw [hsq, Int.add_mul, Int.one_mul, Int.mul_assoc q (q - 2), Int.mul_add q]
        omega
      refine ⟨6 * (q * c1 + 1) + 2 * c1 - ((q - 2) * (q * c0 + 1) + c0), ?_⟩
      change (2 : Int) ^ (k + 2) * chebSeq p x1 (k + 2) - 1 =
        q * (6 * (q * c1 + 1) + 2 * c1 - ((q - 2) * (q * c0 + 1) + c0))
      rw [hstep, hx1, hx0, he1, he2, Int.mul_sub]
      omega
