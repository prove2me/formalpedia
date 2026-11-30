-- Prove2me | Theorems.hex_44.hex_e6.Thm_GlobalTheory_T_dense_compact_support_schwartz
-- name    : GlobalTheory.T.dense_compact_support_schwartz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:45.144059+00:00
-- url     : https://prove2.me/theorems/44e6cc87-ba62-4193-a134-7a5793cb062f
-- title:
--   T: dense compact support schwartz
-- statement:
--   The T construction uses the dense compact support schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseCompactSupportSchwartzStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseCompactSupportSchwartzStatement.lean#L6-L8

import Mathlib
import Definitions.hex_ea.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartz
import Mathlib
import Definitions.hex_5b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseCompactSupportSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.dense_compact_support_schwartz : ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V],
    Dense {φ : SchwartzMap V ℂ | HasCompactSupport (⇑φ)} := by sorry
