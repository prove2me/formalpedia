-- Prove2me | Theorems.hex_11.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_disc_rpow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.disc_rpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:26.517828+00:00
-- url     : https://prove2.me/theorems/11ce6831-bfcf-5c6a-ba1d-4f9bfd6fb54d
-- title:
--   Trace Integrality: disc rpow
-- statement:
--   The Trace Integrality construction uses the disc rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L81-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L81-L94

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.disc_rpow (D : D7) :
    (((discr D.host.E).natAbs : ℝ) ^ 2) ^ (1 / (finrank ℚ D.host.E : ℝ)) = (2 * D.host.v) ^ 2 := by sorry
