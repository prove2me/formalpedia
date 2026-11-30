-- Prove2me | Theorems.hex_04.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_r1sRestB_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sRestB_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:21:58.797383+00:00
-- url     : https://prove2.me/theorems/049e00c6-6bcd-56fd-97a0-944c32b66c46
-- title:
--   Formal Series Bounds: r1s Rest B holds
-- statement:
--   The Formal Series Bounds construction uses the r1s Rest B holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffOneAlongCvLg.lean#L91-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffOneAlongCvLg.lean#L91-L122

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
open SelfConjCharts

theorem Formalism.L2.FormalSeriesBounds.r1sRestB_holds : OtherGroupCurvesClosed := by sorry
