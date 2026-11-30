-- Prove2me | Theorems.hex_41.hex_e8.Thm_Formalism_L2_FormalSeriesBounds_r1sHResc_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sHResc_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:41.257425+00:00
-- url     : https://prove2.me/theorems/41e8dcd5-e7b1-5ecc-b37a-d235734ae0ff
-- title:
--   Formal Series Bounds: r1s HResc holds
-- statement:
--   The Formal Series Bounds construction uses the r1s HResc holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfTwo.lean#L12-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfTwo.lean#L12-L12

import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Definitions.hex_8d.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_RescaleInV
import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds

theorem Formalism.L2.FormalSeriesBounds.r1sHResc_holds : GaugeRescalingSymmetry := by sorry
