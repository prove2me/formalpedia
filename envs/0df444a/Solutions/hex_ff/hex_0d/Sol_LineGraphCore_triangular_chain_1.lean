-- Prove2me | solution 1 for LineGraphCore.triangular_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:41:41.475488+00:00
-- url     : https://prove2.me/submissions/44566825-b9cd-44cf-a9d2-4acc1274d8bd

theorem solution (n : Nat) :
    2 ∣ 2 * (n - 4) :=
  Nat.dvd_mul_right 2 (n - 4)
