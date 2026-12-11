-- Prove2me | solution 1 for SchmidtHolonomyMatching.T13_paw_discriminant_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:35:23.394886+00:00
-- url     : https://prove2.me/submissions/187a52f8-650a-439e-9ab9-5e773ae31eb2

theorem solution :
    (2 * 2 - 2 * 2 + 17 : Int) = 17 ∧
    (3 * 3 - 2 * 3 + 17 : Int) = 20 ∧
    (4 * 4 - 2 * 4 + 17 : Int) = 25 := by
  decide
