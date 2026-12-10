-- Prove2me | solution 1 for YmActionUniversality.total_certificate_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:51:18.932825+00:00
-- url     : https://prove2.me/submissions/20b70393-6fe6-4394-8f56-6d6afe29eeb5

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution : allComparisons.length = 24 ∧ (allComparisons.filter (fun r => r.twoJ ≥ 2)).length = 18 ∧ allCrossings.length = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
