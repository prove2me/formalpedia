-- Prove2me | Theorems.hex_34.hex_f8.Thm_Formalism_MainNotions_G_GLWeightTheory_highest_weight_dominant_holds
-- name    : Formalism.MainNotions.G.GLWeightTheory.highest_weight_dominant_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:19:25.751588+00:00
-- url     : https://prove2.me/theorems/34f8b536-be0a-5f9d-bc7b-3979237ca621
-- title:
--   GLWeight Theory: highest weight dominant holds
-- statement:
--   The GLWeight Theory construction uses the highest weight dominant holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightDominantHolds.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/HighestWeightDominantHolds.lean#L39-L43

import Definitions.hex_e1.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MemWeightSpaceIffDiagonalRep
import Definitions.hex_20.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HighestWeightDominantHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing

theorem Formalism.MainNotions.G.GLWeightTheory.highest_weight_dominant_holds : HighestWeightDominant := by sorry
