-- Prove2me | solution 1 for HunterOddResolution.beta_regime3_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:54:31.093032+00:00
-- url     : https://prove2.me/submissions/8f7c331f-b174-4780-9cb4-ce7841578a92

theorem solution (A B Q T : Nat) (hQ : 0 < Q) (hAB : A < B) (hQT : Q < T) :
    Q * A < T * B ∧ Q * Q < T * T := by
  constructor
  · have h1 : Q * A < Q * B := Nat.mul_lt_mul_of_pos_left hAB hQ
    have h2 : Q * B < T * B := Nat.mul_lt_mul_of_pos_right hQT (Nat.lt_of_le_of_lt (Nat.zero_le A) hAB)
    exact Nat.lt_trans h1 h2
  · exact Nat.mul_lt_mul'' hQT hQT
