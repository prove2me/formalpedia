-- Prove2me | solution 1 for FrontierF132.mixed_torus_c4_c6_c7_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:00:21.785106+00:00
-- url     : https://prove2.me/submissions/d5510c78-544f-44be-9684-6be71545b846

theorem solution :
    let delta : Nat := 5 * (1 * 16 * 7) + 12 * 32
    delta = 944 ∧ (2 ^ 3 * 118 : Nat) = 944 := by
  decide
