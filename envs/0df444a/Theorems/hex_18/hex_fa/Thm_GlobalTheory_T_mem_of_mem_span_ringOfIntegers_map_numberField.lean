-- Prove2me | Theorems.hex_18.hex_fa.Thm_GlobalTheory_T_mem_of_mem_span_ringOfIntegers_map_numberField
-- name    : GlobalTheory.T.mem_of_mem_span_ringOfIntegers_map_numberField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:32:09.793148+00:00
-- url     : https://prove2.me/theorems/18fad09d-aa1a-4d33-bd02-4617cb0d5333
-- title:
--   T: mem of mem span ring Of Integers map number Field
-- statement:
--   The T construction uses the mem of mem span ring Of Integers map number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberFieldStatement.lean#L6-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfMemSpanRingOfIntegersMapNumberFieldStatement.lean#L6-L9

import Mathlib
import Definitions.hex_d8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberField
import Mathlib
import Definitions.hex_4b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfMemSpanRingOfIntegersMapNumberFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_of_mem_span_ringOfIntegers_map_numberField : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] (j : K →+* K') (n : ℕ)
    (N : Submodule (𝓞 K) (Fin n → K)) (w : Fin n → K),
    (fun i => j (w i)) ∈ Submodule.span (𝓞 K') ((fun (c : Fin n → K) i => j (c i)) '' (N : Set (Fin n → K))) → w ∈ N := by sorry
