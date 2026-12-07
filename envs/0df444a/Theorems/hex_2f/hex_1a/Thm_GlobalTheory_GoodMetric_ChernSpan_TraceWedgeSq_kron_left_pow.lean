-- Prove2me | Theorems.hex_2f.hex_1a.Thm_GlobalTheory_GoodMetric_ChernSpan_TraceWedgeSq_kron_left_pow
-- name    : GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.kron_left_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:37:59.4167+00:00
-- url     : https://prove2.me/theorems/2f1a3554-eb3f-58f0-9f12-d38cd0b8da80
-- title:
--   Trace Wedge Sq: kron left pow
-- statement:
--   The Trace Wedge Sq construction uses the kron left pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L125-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TwoMulTraceExteriorSquareDerivationPow.lean#L125-L130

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

theorem GlobalTheory.GoodMetric.ChernSpan.TraceWedgeSq.kron_left_pow (L : Matrix (Fin M) (Fin M) R) (m : ℕ) :
    (Matrix.kroneckerMap (· * ·) L (1 : Matrix (Fin M) (Fin M) R)) ^ m =
      Matrix.kroneckerMap (· * ·) (L ^ m) (1 : Matrix (Fin M) (Fin M) R) := by sorry
