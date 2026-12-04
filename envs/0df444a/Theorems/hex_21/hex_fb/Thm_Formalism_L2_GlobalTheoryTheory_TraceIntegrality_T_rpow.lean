-- Prove2me | Theorems.hex_21.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_T_rpow
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.T_rpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:26:18.722672+00:00
-- url     : https://prove2.me/theorems/21fbfbba-838e-533d-ae35-5a6239c88a45
-- title:
--   Trace Integrality: T rpow
-- statement:
--   The Trace Integrality construction uses the T rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L96-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L96-L106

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.T_rpow (D : D7) (u : D.what₂.Word) :
    (((Tu D u ^ (2 * D.R.f) : ℕ) : ℝ)) ^ (1 / (finrank ℚ D.host.E : ℝ)) = (Tu D u : ℝ) := by sorry
