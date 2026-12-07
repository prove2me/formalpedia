-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingDecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:05:45.603354+00:00
-- url     : https://prove2.me/submissions/575e1606-e655-45e0-886f-41f2113f8303

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
