-- Prove2me | solution 2 for Kyprianou.Ch10.Draft.result_10_2_reverse
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T19:49:16.815479+00:00
-- url     : https://prove2.me/submissions/8d6702e5-60a5-465d-a441-ca00b571bfb6

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_a5.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (T : Mechanism.Parameters),
      Kyprianou.Ch10.StageDPathwise.theorem10_2_reverse_extended T := by
  intro T
  exact Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete T
