-- Prove2me | Theorems.hex_24.hex_7a.Thm_Formalism_MainNotions_G_GLWeightTheory_twist_exponents_are_weight_entries
-- name    : Formalism.MainNotions.G.GLWeightTheory.twist_exponents_are_weight_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:44:01.423739+00:00
-- url     : https://prove2.me/theorems/247adae3-164d-5391-99b7-63fc840c326e
-- title:
--   GLWeight Theory: twist exponents are weight entries
-- statement:
--   The GLWeight Theory construction uses the twist exponents are weight entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LaurentDegreesSubstitutionSubset.lean#L122-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LaurentDegreesSubstitutionSubset.lean#L122-L184

import Definitions.hex_63.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_SpecialiseGenericMatrixInverse
import Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.twist_exponents_are_weight_entries : TwistExponentsAreWeightEntries := by sorry
