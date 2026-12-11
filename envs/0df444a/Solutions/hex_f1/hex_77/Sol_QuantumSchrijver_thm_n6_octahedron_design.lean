-- Prove2me | solution 1 for QuantumSchrijver.thm_n6_octahedron_design
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:46:08.675995+00:00
-- url     : https://prove2.me/submissions/3be4d892-7a9a-4cbd-985f-5f6d44e04f00

theorem solution :
    (6 : Int) * (4 + 4 * 1) = 48 ∧
    ((72 : Int) + 48) * 3 = 5 * 72 := by
  decide
