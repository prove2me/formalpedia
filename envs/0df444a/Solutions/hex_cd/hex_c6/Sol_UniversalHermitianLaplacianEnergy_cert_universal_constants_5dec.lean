-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cert_universal_constants_5dec
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:53:48.955674+00:00
-- url     : https://prove2.me/submissions/4b8f8f31-d56b-41d4-b50f-c16dd6a63d55

theorem solution :
    (296295 * 27 < 8 * 1000000 ∧ 8 * 1000000 < 296305 * 27) ∧
    (105465 * 256 < 27 * 1000000 ∧ 27 * 1000000 < 105475 * 256) := by
  decide
