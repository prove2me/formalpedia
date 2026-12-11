-- Prove2me | solution 1 for BarnardSteinerbergerSharp.d_omega_numerator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:50:32.299081+00:00
-- url     : https://prove2.me/submissions/4f2b3124-631c-4f8b-806f-9a19e48089d1

theorem solution (t : Int) :
    -4 * (1 + t * t) + 2 * (1 + 2 * (t * t)) = -2 := by omega
