-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.canonical_edge_involution_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T08:02:14.725422+00:00
-- url     : https://prove2.me/submissions/1209592f-7f5d-40b2-b94b-cb6cb8dc12fe

import Mathlib
import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (ji jj : Int) :
    jj * jj = ji * ji ↔ (jj - ji) * (jj + ji) = 0 := by
  constructor
  · intro h; nlinarith [h]
  · intro h; nlinarith [h]
