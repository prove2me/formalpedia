-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingTailInterV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:14:21.559744+00:00
-- url     : https://prove2.me/submissions/75a2cf20-7ef7-4a5f-bfb8-9af6de0bc470

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_94.hex_a4.Thm_Kyprianou_Ch06_Bridges_tailResidualLtIffV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (life : WithTop NNReal) (s t : NNReal)
    (hfin : life ≠ ⊤) (hle : s ≤ life.untopD 0) :
    (t : WithTop NNReal) <
      (if life = ⊤ then (⊤ : WithTop NNReal) else (((life.untopD 0 - s : NNReal)) : WithTop NNReal)) ↔
      ((s + t : NNReal) : WithTop NNReal) < life := by
  exact Kyprianou.Ch06.Bridges.tailResidualLtIffV2 life s t hfin hle
