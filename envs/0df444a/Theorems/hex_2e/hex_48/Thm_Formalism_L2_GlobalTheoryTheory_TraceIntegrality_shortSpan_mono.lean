-- Prove2me | Theorems.hex_2e.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shortSpan_mono
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_mono
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:24.551573+00:00
-- url     : https://prove2.me/theorems/2e4840cf-25c8-558a-8dc0-75e33608cc34
-- title:
--   Trace Integrality: short Span mono
-- statement:
--   The Trace Integrality construction uses the short Span mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L16-L20

import Definitions.hex_12.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLemTMain
import Definitions.hex_b6.hex_0a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortSpan
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.shortSpan_mono (S : HSpace E) (q : ℕ) {ρ ρ' : ℝ} (h : ShortSpan S q ρ) (hle : ρ ≤ ρ') :
    ShortSpan S q ρ' := by sorry
