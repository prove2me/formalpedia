-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.B3.measurableSet_Quad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:24:32.968323+00:00
-- url     : https://prove2.me/submissions/a5f729cf-a499-4462-ac13-8d4fc7624928

import Mathlib
import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_65.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeEqualityFromTestFunctions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B3
open Formalism.FourierDecayAlt.B
theorem solution : MeasurableSet Quad := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Quad; first | fun_prop | continuity | measurability | simp_all | aesop)
