-- Prove2me | Theorems.hex_2f.hex_11.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_rho_le
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rho_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:06:19.920321+00:00
-- url     : https://prove2.me/theorems/2f11d595-790e-5c3a-bf2f-92349dc410e7
-- title:
--   Trace Integrality: rho le
-- statement:
--   The Trace Integrality construction uses the rho le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L108-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PShortFrame.lean#L108-L129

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.rho_le (D : D7) (u : D.what₂.Word) (n : ℕ) (hn : 1 ≤ n) (q : ℝ) (hq0 : 0 ≤ q) (hq : q ≤ (Tu D u : ℝ)) :
    18 * (n : ℝ) ^ 2 * (q * (2 * D.host.v) ^ 2) + 18 ≤ msRho D u 90 n := by sorry
