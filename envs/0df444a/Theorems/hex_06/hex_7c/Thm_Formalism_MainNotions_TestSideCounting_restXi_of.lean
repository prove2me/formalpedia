-- Prove2me | Theorems.hex_06.hex_7c.Thm_Formalism_MainNotions_TestSideCounting_restXi_of
-- name    : Formalism.MainNotions.TestSideCounting.restXi_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:05:43.44293+00:00
-- url     : https://prove2.me/theorems/067cda35-1067-57b9-a89b-046a9a3b35f0
-- title:
--   Test Side Counting: rest Xi of
-- statement:
--   The Test Side Counting construction uses the rest Xi of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L188-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Lemma4ElementZero.lean#L188-L202

import Definitions.hex_84.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4Realisable
import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.restXi_of (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg CH CE C6 C18 : ℝ)
    (hN : RestXiN D CLa Ck Crk Cdeg CH CE C6 C18) (hD : RestND CLa) : RestXi D CLa Ck Crk Cdeg CH CE C6 C18 := by sorry
