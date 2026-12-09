-- Prove2me | solution 1 for QuantumDivergenceSynchronization.c5_outplane_symmetrized_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:45:44.90772+00:00
-- url     : https://prove2.me/submissions/e71a2daf-b21a-4287-9cf1-59eceb88556c

theorem solution (A B C D : Int) (hBC : B = C) :
    (A - B + C - D) - (A + B - C - D) = 0 := by
  omega
