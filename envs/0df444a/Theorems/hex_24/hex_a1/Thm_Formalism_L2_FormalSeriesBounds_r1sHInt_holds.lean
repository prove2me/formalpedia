-- Prove2me | Theorems.hex_24.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_r1sHInt_holds
-- name    : Formalism.L2.FormalSeriesBounds.r1sHInt_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:04:14.341171+00:00
-- url     : https://prove2.me/theorems/24a17b78-6a80-52ce-9030-7b6d36ae7636
-- title:
--   Formal Series Bounds: r1s HInt holds
-- statement:
--   The Formal Series Bounds construction uses the r1s HInt holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfTwo.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentitySelfConjOfTwo.lean#L9-L10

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

theorem Formalism.L2.FormalSeriesBounds.r1sHInt_holds : IntegralUnitFamilies := by sorry
