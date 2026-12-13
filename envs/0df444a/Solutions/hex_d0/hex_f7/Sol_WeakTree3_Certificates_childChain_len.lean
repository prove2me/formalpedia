-- Prove2me | solution 1 for WeakTree3.Certificates.childChain_len
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T09:21:40.86578+00:00
-- url     : https://prove2.me/submissions/1e48cae5-0373-4f94-be3c-1aa8fb016f65

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Definitions.hex_b0.hex_1f.Def_WeakTree3_native
theorem solution : WeakTree3.DepthOneOpening.childChainPoints.length ≤ 6570 := by
  simp [WeakTree3.DepthOneOpening.childChainPoints, WeakTree3.DepthOneOpening.allShortForks,
    WeakTree3.DepthOneOpening.doubles, List.length_flatMap, List.map_const']

