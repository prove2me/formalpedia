-- Prove2me | solution 1 for CartanSymmetricSpaceSync.su3_su4_conformal_negativity_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:42:59.686899+00:00
-- url     : https://prove2.me/submissions/bb9505dc-6451-4310-9457-7118d79f104b

theorem solution :
    (7 : Int) * 7 + 24 * 24 = 25 * 25 ∧
    2 * (25 - 24 : Int) * (7 * 25 - 10 * 24) = -130 ∧ (-130 : Int) < 0 ∧
    (25 - 24 : Int) * (3 * 25 - 5 * 24) = -45 ∧ (-45 : Int) < 0 := by
  decide
