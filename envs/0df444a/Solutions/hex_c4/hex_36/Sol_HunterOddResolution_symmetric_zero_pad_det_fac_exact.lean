-- Prove2me | solution 1 for HunterOddResolution.symmetric_zero_pad_det_fac_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:50:29.868859+00:00
-- url     : https://prove2.me/submissions/1639a81e-e9aa-4066-a442-0ff23eb7ba7d

theorem solution (r k : Nat) (hr : 1 ≤ r) (_hk : 2 ≤ k) :
    2 * (k - 1) + 2 * r = (r + (k - 1)) + (r + (k - 1)) ∧
    2 * (k - 1) < 2 * (r + (k - 1)) := by
  constructor
  · rw [Nat.two_mul (k - 1), Nat.two_mul r]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · exact Nat.mul_lt_mul_of_pos_left (Nat.lt_add_of_pos_left hr) (by decide)
