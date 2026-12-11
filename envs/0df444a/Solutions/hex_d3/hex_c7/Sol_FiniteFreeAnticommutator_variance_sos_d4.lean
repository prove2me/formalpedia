-- Prove2me | solution 1 for FiniteFreeAnticommutator.variance_sos_d4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:38:35.649148+00:00
-- url     : https://prove2.me/submissions/38d01e42-7b32-48ed-baa9-c0e268b010e1

theorem solution (a1 a2 a3 a4 : Int) :
    let s1 := a1 + a2 + a3 + a4
    let s2 := a1 * a2 + a1 * a3 + a1 * a4 + a2 * a3 + a2 * a4 + a3 * a4
    3 * (s1 * s1) - 8 * s2 =
      (a1 - a2) * (a1 - a2) + (a1 - a3) * (a1 - a3) + (a1 - a4) * (a1 - a4) +
      (a2 - a3) * (a2 - a3) + (a2 - a4) * (a2 - a4) + (a3 - a4) * (a3 - a4) := by
  grind
