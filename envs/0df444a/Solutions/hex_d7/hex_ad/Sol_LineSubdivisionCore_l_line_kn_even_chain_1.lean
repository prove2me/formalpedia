-- Prove2me | solution 1 for LineSubdivisionCore.l_line_kn_even_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:47:14.657823+00:00
-- url     : https://prove2.me/submissions/882936fc-1b8f-4960-841a-da8d53ac1486

theorem solution (n : Nat) :
    2 ∣ (2 * (n - 1)) :=
  Nat.dvd_mul_right 2 (n - 1)
