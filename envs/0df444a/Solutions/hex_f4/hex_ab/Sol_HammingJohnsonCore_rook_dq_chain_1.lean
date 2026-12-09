-- Prove2me | solution 1 for HammingJohnsonCore.rook_dq_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:33:03.603323+00:00
-- url     : https://prove2.me/submissions/8c776fb7-f348-468b-9e15-b0ddbe5fbc47

theorem solution (q t : Nat) :
    t ∣ ((2 * q - 3) * t) :=
  Nat.dvd_mul_left t (2 * q - 3)
