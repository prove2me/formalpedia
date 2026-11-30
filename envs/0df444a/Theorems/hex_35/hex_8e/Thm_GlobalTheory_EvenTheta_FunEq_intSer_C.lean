-- Prove2me | Theorems.hex_35.hex_8e.Thm_GlobalTheory_EvenTheta_FunEq_intSer_C
-- name    : GlobalTheory.EvenTheta.FunEq.intSer_C
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:04:56.59343+00:00
-- url     : https://prove2.me/theorems/358e996f-bdec-5e45-9e25-7813dfd8a796
-- title:
--   Fun Eq: int Ser C
-- statement:
--   The Fun Eq construction uses the int Ser C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneFunctionalEquationPadic.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PowerSeriesCoeffNormLeOneFunctionalEquationPadic.lean#L23-L28

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_0b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesCoeffNormLeOneFunctionalEquationPadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta GlobalTheory.EvenTheta.FunEq
open PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
omit [IsUltrametricDist K]

theorem GlobalTheory.EvenTheta.FunEq.intSer_C {c : K} (hc : ‖c‖ ≤ 1) : IntSer (C c : K⟦X⟧) := by sorry
