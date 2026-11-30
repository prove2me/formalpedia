-- Prove2me | Theorems.hex_2f.hex_c5.Thm_Formalism_InvariantFactorPaths_PW_weightZeroProj_weight
-- name    : Formalism.InvariantFactorPaths.PW.weightZeroProj_weight
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:20:10.336696+00:00
-- url     : https://prove2.me/theorems/2fc540c5-2841-4721-8431-bffffabe88ea
-- title:
--   PW: weight Zero Proj weight
-- statement:
--   The PW construction uses the weight Zero Proj weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/TypeInt.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/ThetaLogCoordinates/TraceIsometryWeights/SchurTraceProofs/TypeInt.lean#L26-L33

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
variable {K U V : Type} [Field K] [CharZero K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] {n : ℕ}

theorem Formalism.InvariantFactorPaths.PW.weightZeroProj_weight (G₁ : GlW K U n) (G₂ : GlW K V n) (S : Finset (Fin n → ℤ)) (φ : U →ₗ[K] V) (c : Fin n) :
    homAct G₁.E G₂.E c c (pr0 G₁ G₂ S φ) = 0 := by sorry
