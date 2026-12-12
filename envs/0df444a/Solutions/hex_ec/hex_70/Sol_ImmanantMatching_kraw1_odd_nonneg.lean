-- Prove2me | solution 1 for ImmanantMatching.kraw1_odd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:58:42.394659+00:00
-- url     : https://prove2.me/submissions/6c292135-6427-4d05-b9c3-0e35ee540a5b

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem solution (m k : Int) (hk : k ≤ m) : kraw1 (2 * m) k ≥ 0 := by
  unfold kraw1; omega
