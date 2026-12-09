-- Prove2me | solution 1 for HammingJohnsonCore.hamming_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:28:32.003743+00:00
-- url     : https://prove2.me/submissions/89137462-c6ab-4d5f-a166-05e188971ad9

theorem solution (d q : Nat) (hd : 2 ≤ d) :
    (d * q * (q - 1)) ∣ (d * (q - 1) * q ^ (d - 1)) := by
  have hpow : q ^ (d - 1) = q * q ^ (d - 2) := by
    have : d - 1 = (d - 2) + 1 := by omega
    rw [this, Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  refine ⟨q ^ (d - 2), ?_⟩
  calc
    d * (q - 1) * (q * q ^ (d - 2))
        = (d * (q - 1) * q) * q ^ (d - 2) := by rw [← Nat.mul_assoc]
    _ = (d * q * (q - 1)) * q ^ (d - 2) := by rw [Nat.mul_right_comm d (q - 1) q]
