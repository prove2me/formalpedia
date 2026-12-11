-- Prove2me | solution 1 for ReinhartNDL.cert_imbalance_threshold_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:42:55.310526+00:00
-- url     : https://prove2.me/submissions/d236d84f-17e5-42b5-adf2-49a373ee77a0

import Definitions.hex_34.hex_95.Def_ReinhartNormalizedDistanceLaplacianCore_8JDTRK

open ReinhartNDL

theorem solution :
    (21 * 241 * 11 * 2 < 12 * 10000) ∧
    ((21 * 4 * 11 * 2) * (21 * 4 * 11 * 2) * 100 < 3 * (12 * 1000) * (12 * 1000)) := by
  decide
