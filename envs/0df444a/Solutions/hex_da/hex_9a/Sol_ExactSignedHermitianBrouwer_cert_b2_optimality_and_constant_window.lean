-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cert_b2_optimality_and_constant_window
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:07:52.83818+00:00
-- url     : https://prove2.me/submissions/d2f87d47-91e5-466f-a9cd-2a7cb344dab2

theorem solution :
    ((1 : Nat) ^ 3 * 16 < 27 * 1 ^ 4) ∧
    ((5 : Nat) ^ 3 * 16 < 27 * 3 ^ 4) ∧
    ((7 : Nat) ^ 3 * 16 < 27 * 4 ^ 4) ∧
    ((9 : Nat) ^ 3 * 16 < 27 * 5 ^ 4) ∧
    ((59527 : Nat) ^ 3 * 128 < 27 * 100000 ^ 3) ∧
    (27 * 100000 ^ 3 < (59528 : Nat) ^ 3 * 128) := by
  decide
