-- Prove2me | Theorems.hex_0b.hex_f5.Thm_GlobalTheory_SimNormSq_commute_aeval_of_commute
-- name    : GlobalTheory.SimNormSq.commute_aeval_of_commute
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:34.969643+00:00
-- url     : https://prove2.me/theorems/0bf52ba9-8c70-5501-bb28-c4a8f6735a92
-- title:
--   Sim Norm Sq: commute aeval of commute
-- statement:
--   The Sim Norm Sq construction uses the commute aeval of commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L9-L14

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.SimNormSq
open Polynomial

theorem GlobalTheory.SimNormSq.commute_aeval_of_commute {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {x y : A} (h : Commute y x) (p : R[X]) : Commute y (aeval x p) := by sorry
