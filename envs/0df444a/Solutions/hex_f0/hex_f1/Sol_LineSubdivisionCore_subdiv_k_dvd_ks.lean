-- Prove2me | solution 1 for LineSubdivisionCore.subdiv_k_dvd_ks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:50:41.111392+00:00
-- url     : https://prove2.me/submissions/f7464600-5aed-4ff9-8a97-102142d17a32

theorem solution (k s : Nat) :
    k ∣ (k * s) :=
  Nat.dvd_mul_right k s
