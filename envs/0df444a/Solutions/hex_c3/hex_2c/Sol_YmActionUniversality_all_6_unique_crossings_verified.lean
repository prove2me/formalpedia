-- Prove2me | solution 1 for YmActionUniversality.all_6_unique_crossings_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:50:52.312661+00:00
-- url     : https://prove2.me/submissions/34506a67-dd24-493e-8b8d-491f10832a9d

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution : allCrossings.all checkCrossing = true ∧ crossingsStrictlyIncreasing allCrossings = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
