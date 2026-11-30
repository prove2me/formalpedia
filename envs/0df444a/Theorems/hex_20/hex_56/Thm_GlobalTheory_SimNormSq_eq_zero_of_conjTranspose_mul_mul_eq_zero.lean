-- Prove2me | Theorems.hex_20.hex_56.Thm_GlobalTheory_SimNormSq_eq_zero_of_conjTranspose_mul_mul_eq_zero
-- name    : GlobalTheory.SimNormSq.eq_zero_of_conjTranspose_mul_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:29:33.767872+00:00
-- url     : https://prove2.me/theorems/20569b36-69cd-5780-b5b3-878121b67280
-- title:
--   Sim Norm Sq: eq zero of conj Transpose mul mul eq zero
-- statement:
--   The Sim Norm Sq construction uses the eq zero of conj Transpose mul mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalEqZeroOfSqEqZeroOfPosDefSimilitude.lean#L16-L25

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

theorem GlobalTheory.SimNormSq.eq_zero_of_conjTranspose_mul_mul_eq_zero {n : ℕ} {H A : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) (h : Aᴴ * H * A = 0) : A = 0 := by sorry
