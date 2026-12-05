-- Prove2me | Theorems.hex_43.hex_50.Thm_GlobalTheory_TorFin_WordSpan_wop_zero
-- name    : GlobalTheory.TorFin.WordSpan.wop_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:17:28.368649+00:00
-- url     : https://prove2.me/theorems/4350d69e-3197-5280-81f8-82e91109f87b
-- title:
--   Word Span: wop zero
-- statement:
--   The Word Span construction uses the wop zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EnvelopingAlgebraLineWords.lean#L73-L74

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingAlgebraLineWords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.WordSpan
variable {n : ℕ} {G : Type} [Group G]

theorem GlobalTheory.TorFin.WordSpan.wop_zero (f : G → ℂ) : wop (0 : List (ℝ → G) →₀ ℂ) f = 0 := by sorry
