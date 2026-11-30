-- Prove2me | Theorems.hex_14.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_logs_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.logs_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:08:00.153504+00:00
-- url     : https://prove2.me/theorems/14e34156-5839-436f-8191-dbc39c415da7
-- title:
--   Pf: logs of
-- statement:
--   The Pf construction uses the logs of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L93-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FourDepthLtConductorOfBounds.lean#L93-L128

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.logs_of {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) :
    1 ≤ lgA X.p X.a X.m ∧ lgA X.p X.a X.m ≤ 3 * Real.logb X.p X.ar ∧
      0 ≤ Real.logb X.p X.a ∧ Real.logb X.p X.a ≤ 2 * Real.logb X.p X.ar := by sorry
