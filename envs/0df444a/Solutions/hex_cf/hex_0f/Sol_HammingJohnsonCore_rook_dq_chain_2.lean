-- Prove2me | solution 1 for HammingJohnsonCore.rook_dq_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:33:20.059364+00:00
-- url     : https://prove2.me/submissions/46ce069f-0dee-4e03-8e7a-540e76a568f0

theorem solution (q t : Nat) :
    ((2 * q - 3) * t) ∣ (q * ((2 * q - 3) * t)) :=
  Nat.dvd_mul_left ((2 * q - 3) * t) q
