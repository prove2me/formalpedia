-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.lop_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:11.927142+00:00
-- url     : https://prove2.me/submissions/f057e5a3-b5f5-44a9-aa2c-a0a9e97baa9a

import Definitions.hex_d5.hex_45.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementA
import Definitions.hex_46.hex_cb.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_InvInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset
variable {K W ι : Type} [Field K] [AddCommGroup W] [Module K W] [DecidableEq ι]
theorem solution (A B X : Module.End K W) : lop A B X = A * X * B := by 
  rfl
