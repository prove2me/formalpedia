-- Prove2me | Theorems.hex_0c.hex_b1.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_msCount_of
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:54:06.934447+00:00
-- url     : https://prove2.me/theorems/0cb1243f-4ba3-5a36-8932-681373eb9b64
-- title:
--   Trace Integrality: ms Count of
-- statement:
--   The Trace Integrality construction uses the ms Count of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L93-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PMsCount.lean#L93-L128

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.msCount_of (D : D7) (C₀ : ℝ) (hC : 1 ≤ C₀) (hI : IsoCount D C₀) (hQ : DualIdx D) : MsCount D C₀ := by sorry
