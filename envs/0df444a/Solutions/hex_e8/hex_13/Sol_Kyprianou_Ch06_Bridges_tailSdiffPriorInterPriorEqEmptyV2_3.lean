-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailSdiffPriorInterPriorEqEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:33.537737+00:00
-- url     : https://prove2.me/submissions/409f08bd-38a5-45b8-ab70-4930fb240981

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    (({a : NNReal × ExcursionMarkV2 | s < a.1} \ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} = ∅) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold ExcursionMarkV2; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
