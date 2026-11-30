-- Prove2me | Theorems.hex_31.hex_4f.Thm_GlobalTheory_SumIndex_eq_zero_of_sum_eq_zero
-- name    : GlobalTheory.SumIndex.eq_zero_of_sum_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:05.421636+00:00
-- url     : https://prove2.me/theorems/314f26a2-f607-4fa3-9f0f-85f36c9e0b96
-- title:
--   Sum Index: eq zero of sum eq zero
-- statement:
--   The Sum Index construction uses the eq zero of sum eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexISupMapEqPow.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexISupMapEqPow.lean#L22-L32

import Mathlib
import Definitions.hex_cf.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexISupMapEqPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.SumIndex

theorem GlobalTheory.SumIndex.eq_zero_of_sum_eq_zero {ι R V : Type} [Fintype ι] [DecidableEq ι] [Ring R] [AddCommGroup V]
    [Module R V] (S : ι → Submodule R V) (hS : iSupIndep S) (y : ι → V) (hy : ∀ a, y a ∈ S a)
    (h0 : ∑ a, y a = 0) (b : ι) : y b = 0 := by sorry
