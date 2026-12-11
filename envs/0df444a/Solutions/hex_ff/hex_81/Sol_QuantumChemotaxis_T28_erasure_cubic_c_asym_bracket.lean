-- Prove2me | solution 1 for QuantumChemotaxis.T28_erasure_cubic_c_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:04:53.643234+00:00
-- url     : https://prove2.me/submissions/7bd6a186-48ae-45e6-a0e5-f7985ad53915

theorem solution :
    ((64 * 3443 * 3443 * 3443 - 325 * 3443 * 3443 * 1000 +
      416 * 3443 * 1000000 - 192 * 1000000000 : Int) < 0) ∧
    ((64 * 3444 * 3444 * 3444 - 325 * 3444 * 3444 * 1000 +
      416 * 3444 * 1000000 - 192 * 1000000000 : Int) > 0) := by
  decide
