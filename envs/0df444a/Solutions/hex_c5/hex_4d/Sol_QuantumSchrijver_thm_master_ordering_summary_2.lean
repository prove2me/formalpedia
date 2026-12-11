-- Prove2me | solution 2 for QuantumSchrijver.thm_master_ordering_summary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:49:41.2044+00:00
-- url     : https://prove2.me/submissions/06a3d4aa-e64b-424f-a4f8-146761d37eff

theorem solution :
    (4 : Int) * 256 < 421 * 3 ∧
    (421 : Int) * 3 < 5 * 256 ∧
    (5 : Int) * 4 < 7 * 3 ∧
    (7 : Int) * 27 < 52 * 4 ∧
    (52 : Int) < 2 * 27 := by
  decide
