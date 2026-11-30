-- Prove2me | Theorems.hex_34.hex_8f.Thm_P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7
-- name    : P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:09:34.581126+00:00
-- url     : https://prove2.me/theorems/348fd82f-3ba0-55b8-98e2-dc8785b03b24
-- title:
--   P2 M Global Theory Norm Sign sigma Of mul  ebe98962f7d7: P2 M Global Theory Norm Sign sigma Of mul  ebe98962f7d7
-- statement:
--   The P2 M Global Theory Norm Sign sigma Of mul  ebe98962f7d7 construction uses the P2 M Global Theory Norm Sign sigma Of mul  ebe98962f7d7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L179-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/QuadraticCharNegOne.lean#L179-L182

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_10.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QuadraticCharNegOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
open Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.NormSign

theorem P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7 {R : Ranks} (H : Host R) (g g' : R.GG) (x : H.E) :
    H.sigmaOf (g * g') x = H.sigmaOf g (H.sigmaOf g' x) := by sorry

alias «GlobalTheory».«NormSign».«sigmaOf_mul'» := P2M_GlobalTheory_NormSign_sigmaOf_mul__ebe98962f7d7
