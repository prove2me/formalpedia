-- Prove2me | solution 1 for GraphProductCore.blowup_chain_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:35:03.3152+00:00
-- url     : https://prove2.me/submissions/a2a06464-839d-4b92-ba65-6ed090eaeeb6

theorem solution (a m s1 s2 : Nat) (h : s1 ∣ s2) :
    (a * m * m * s1) ∣ (a * m * m * s2) :=
  Nat.mul_dvd_mul_left (a * m * m) h
