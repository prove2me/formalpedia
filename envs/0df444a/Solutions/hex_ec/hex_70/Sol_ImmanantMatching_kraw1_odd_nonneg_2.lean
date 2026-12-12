-- Prove2me | solution 2 for ImmanantMatching.kraw1_odd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:00:28.569654+00:00
-- url     : https://prove2.me/submissions/612dc740-fced-4c46-8655-c4b5b6a37df9

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem solution (m k : Int) (hk : k ≤ m) : kraw1 (2 * m) k ≥ 0 := by
  unfold kraw1; omega
