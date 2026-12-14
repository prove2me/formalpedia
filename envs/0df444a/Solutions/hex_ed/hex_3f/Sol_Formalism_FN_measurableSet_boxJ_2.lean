-- Prove2me | solution 2 for Formalism.FN.measurableSet_boxJ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:25:06.898696+00:00
-- url     : https://prove2.me/submissions/0fce0e6a-9b3c-4606-b4bd-67a1f749f929

import Mathlib
import Definitions.hex_46.hex_e9.Def_Formalism_SuccessiveMinima_DefsMink
import Definitions.hex_14.hex_50.Def_Formalism_SuccessiveMinima_SuccessiveMinimaProofs_GjLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped Pointwise ENNReal
noncomputable section
open Formalism Formalism.FN
theorem solution (n j : ℕ) : MeasurableSet (boxJ n j) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold boxJ; first | fun_prop | continuity | measurability | simp_all | aesop)
