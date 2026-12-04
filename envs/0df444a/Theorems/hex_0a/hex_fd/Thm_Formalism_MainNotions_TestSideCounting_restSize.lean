-- Prove2me | Theorems.hex_0a.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_restSize
-- name    : Formalism.MainNotions.TestSideCounting.restSize
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:49:06.398134+00:00
-- url     : https://prove2.me/theorems/0afdb8f0-1d36-5f8b-99c1-93cc42c4aebd
-- title:
--   Test Side Counting: rest Size
-- statement:
--   The Test Side Counting construction uses the rest Size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L168-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/LogSizeBoundLe.lean#L168-L168

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.restSize : RestSize := by sorry
