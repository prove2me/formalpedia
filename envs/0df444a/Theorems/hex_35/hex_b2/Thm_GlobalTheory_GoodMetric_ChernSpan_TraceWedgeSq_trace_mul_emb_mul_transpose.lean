-- Prove2me | Theorems.hex_35.hex_b2.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_trace_mul_emb_mul_transpose
-- name    : GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.trace_mul_emb_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:37:10.845143+00:00
-- url     : https://prove2.me/theorems/35b23e62-f4d8-5765-bd30-003d4400a98d
-- title:
--   Trace Wedge Sq: trace mul emb mul transpose
-- statement:
--   The Trace Wedge Sq construction uses the trace mul emb mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L112-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L112-L119

import Mathlib
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulTraceExteriorSquareDerivationPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped Matrix
open Finset
open GlobalTheory GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq
variable {R : Type} [CommRing R] {M : ℕ}

theorem GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.trace_mul_emb_mul_transpose (A : Matrix (Fin M × Fin M) (Fin M × Fin M) R) :
    (A * (emb R M * (emb R M)ᵀ)).trace = A.trace - ∑ x : Fin M × Fin M, A x (x.2, x.1) := by sorry
