-- Prove2me | solution 2 for YmActionUniversality.all_6_unique_crossings_verified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:52:27.846797+00:00
-- url     : https://prove2.me/submissions/50b03878-04a1-4656-b149-880c9eb0480f

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution :
    allCrossings.all checkCrossing = true ∧
    crossingsStrictlyIncreasing allCrossings = true := by
  decide
