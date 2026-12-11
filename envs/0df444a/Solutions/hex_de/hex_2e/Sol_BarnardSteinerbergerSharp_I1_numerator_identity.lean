-- Prove2me | solution 1 for BarnardSteinerbergerSharp.I1_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:49:47.042573+00:00
-- url     : https://prove2.me/submissions/d45ba2f0-7218-4688-b25b-24dd70fc5683

theorem solution (s2_t t_phi : Int) :
    s2_t + 2 * (1 - s2_t) + 2 * t_phi = 2 - s2_t + 2 * t_phi := by omega
