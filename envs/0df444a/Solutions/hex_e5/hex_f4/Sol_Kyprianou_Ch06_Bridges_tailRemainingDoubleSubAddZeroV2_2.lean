-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingDoubleSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:08:57.637666+00:00
-- url     : https://prove2.me/submissions/43e442fc-8173-4673-8031-c7a18865b3d9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t : NNReal) :
    l.untopD 0 - s - t + 0 = l.untopD 0 - s - t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
