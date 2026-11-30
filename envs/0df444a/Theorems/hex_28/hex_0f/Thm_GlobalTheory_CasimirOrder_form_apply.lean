-- Prove2me | Theorems.hex_28.hex_0f.Thm_GlobalTheory_CasimirOrder_form_apply
-- name    : GlobalTheory.CasimirOrder.form_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:14:30.822443+00:00
-- url     : https://prove2.me/theorems/280ff1c1-20c3-48c8-9454-9a5b471aab3f
-- title:
--   Casimir Order: form apply
-- statement:
--   The Casimir Order construction uses the form apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjugateGramSymm.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjugateGramSymm.lean#L17-L17

import Mathlib
import Definitions.hex_70.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramPosSemidefOfIntForm
import Definitions.hex_a5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjugateGramSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CasimirOrder
open Matrix
variable {O : Type} [Ring O]

theorem GlobalTheory.CasimirOrder.form_apply (s : O →+ O) (φ : O →+ ℤ) (u v : O) : form s φ u v = φ (s u * v) := by sorry

attribute [defeq] GlobalTheory.CasimirOrder.form_apply
