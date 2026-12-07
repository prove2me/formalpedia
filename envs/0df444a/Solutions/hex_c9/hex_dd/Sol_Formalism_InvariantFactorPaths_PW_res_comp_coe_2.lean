-- Prove2me | solution 2 for Formalism.InvariantFactorPaths.PW.res_comp_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:02.010023+00:00
-- url     : https://prove2.me/submissions/329119a2-82ba-4274-8e7f-6d3f8c8218f2

import Definitions.hex_79.hex_75.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_StatementB
import Definitions.hex_f5.hex_0b.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_HomRelationHolds
import Definitions.hex_46.hex_cb.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_InvInt
import Definitions.hex_47.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_TypeInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW
open Finset Formalism.GM.DimensionMonotonicity Formalism.CountingSumsFrames
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {n : ℕ}
theorem solution (G : GlW K V n) (U : Submodule K V) (hU : G.Stable U) (μ : Fin n → ℤ) (x : U) :
    (((res G U hU).comp μ x : U) : V) = G.comp μ (x : V) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
