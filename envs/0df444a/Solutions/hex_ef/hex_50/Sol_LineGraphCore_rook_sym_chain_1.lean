-- Prove2me | solution 1 for LineGraphCore.rook_sym_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:48:06.676098+00:00
-- url     : https://prove2.me/submissions/d143bbeb-e75c-42c7-8714-bbfd01a3c492

theorem solution (m : Nat) :
    2 ∣ 2 * (m - 2) :=
  Nat.dvd_mul_right 2 (m - 2)
