-- Prove2me | Theorems.hex_30.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_log_card_le
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_card_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:39:54.262302+00:00
-- url     : https://prove2.me/theorems/30b286c9-8f08-4d3b-9bd9-bbd20af94361
-- title:
--   Trace Integrality: log card le
-- statement:
--   The Trace Integrality construction uses the log card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L76-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L76-L91

import Definitions.hex_bb.hex_bf.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsFrame
import Definitions.hex_7e.hex_82.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions NumberField Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.log_card_le {K Rc Q n : ℕ} (hK : K ≤ Rc * Q ^ n) (hQ : 1 ≤ Q) (B : ℝ) (hR : Real.log Rc ≤ B)
    (hB : 0 ≤ B + n * Real.log Q) : Real.log K ≤ B + n * Real.log Q := by sorry
