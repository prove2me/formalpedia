-- Prove2me | solution 1 for MitoAtpModulationCert.uncoupler_collapses_passive_catalysis
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:01:45.693265+00:00
-- url     : https://prove2.me/submissions/eb096993-e647-4569-844e-9b036c8feee8

theorem solution (k_cat : Int) :
    (11 * k_cat) * 0 = 0 /\ (10 * k_cat) * 0 = 0 := by
  exact ⟨Int.mul_zero _, Int.mul_zero _⟩
