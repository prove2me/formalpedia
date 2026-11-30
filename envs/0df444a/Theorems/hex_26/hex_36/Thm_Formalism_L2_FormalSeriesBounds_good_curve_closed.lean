-- Prove2me | Theorems.hex_26.hex_36.Thm_Formalism_L2_FormalSeriesBounds_good_curve_closed
-- name    : Formalism.L2.FormalSeriesBounds.good_curve_closed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:31:13.076357+00:00
-- url     : https://prove2.me/theorems/26369f88-77c0-53d5-82ef-6f2ed6aec3a0
-- title:
--   Formal Series Bounds: good curve closed
-- statement:
--   The Formal Series Bounds construction uses the good curve closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L76-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SumRescaleTySTwo.lean#L76-L175

import Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
import Definitions.hex_b3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_SumRescaleTySTwo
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

theorem Formalism.L2.FormalSeriesBounds.good_curve_closed : GoodCurveClosed := by sorry
