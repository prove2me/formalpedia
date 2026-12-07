-- Prove2me | Theorems.hex_13.hex_35.Thm_GlobalTheory_T_two_mul_trace_exteriorSquareDerivation_pow
-- name    : GlobalTheory.T.two_mul_trace_exteriorSquareDerivation_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:10:44.582374+00:00
-- url     : https://prove2.me/theorems/13358be0-d3e5-5893-be9c-363b3fe607c0
-- title:
--   T: two mul trace exterior Square Derivation pow
-- statement:
--   The T construction uses the two mul trace exterior Square Derivation pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPowStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPowStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_01.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.two_mul_trace_exteriorSquareDerivation_pow : ∀ {R : Type} [CommRing R] {M : ℕ} (L : Matrix (Fin M) (Fin M) R) (i : ℕ), 2 * ((wedge2Lie L) ^ i).trace = ((kron L 1 + kron 1 L) ^ i).trace - 2 ^ i * (L ^ i).trace := by sorry
