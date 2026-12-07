-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingNonetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:01:51.069806+00:00
-- url     : https://prove2.me/submissions/76057362-21e3-40b0-ab52-087d2759cf61

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
