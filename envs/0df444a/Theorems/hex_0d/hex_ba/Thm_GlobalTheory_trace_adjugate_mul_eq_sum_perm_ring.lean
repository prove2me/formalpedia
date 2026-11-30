-- Prove2me | Theorems.hex_0d.hex_ba.Thm_GlobalTheory_trace_adjugate_mul_eq_sum_perm_ring
-- name    : GlobalTheory.trace_adjugate_mul_eq_sum_perm_ring
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:42:45.260915+00:00
-- url     : https://prove2.me/theorems/0dba6326-f60f-456d-93bc-7bec0d8bdea8
-- title:
--   Global Theory: trace adjugate mul eq sum perm ring
-- statement:
--   The Global Theory construction uses the trace adjugate mul eq sum perm ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjugateMulEqSumPermRing.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TraceAdjugateMulEqSumPermRing.lean#L8-L27

import Mathlib
import Definitions.hex_13.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceAdjugateMulEqSumPermRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open Polynomial Matrix
open GlobalTheory

theorem GlobalTheory.trace_adjugate_mul_eq_sum_perm_ring {A : Type} [CommRing A] {n : Type} [Fintype n]
    [DecidableEq n] (M B : Matrix n n A) :
    (M.adjugate * B).trace = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : A) *
      ∑ i, (∏ j ∈ Finset.univ.erase i, M (σ j) j) * B (σ i) i := by sorry
