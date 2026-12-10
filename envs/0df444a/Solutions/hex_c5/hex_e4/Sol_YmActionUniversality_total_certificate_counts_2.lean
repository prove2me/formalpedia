-- Prove2me | solution 2 for YmActionUniversality.total_certificate_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:51:54.301423+00:00
-- url     : https://prove2.me/submissions/55f5230e-8168-426f-bdae-5519f5bbf4eb

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution :
    allComparisons.length = 24 ∧
    (allComparisons.filter (fun r => r.twoJ ≥ 2)).length = 18 ∧
    allCrossings.length = 6 := by
  decide
