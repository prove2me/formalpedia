-- Prove2me | Theorems.hex_20.hex_d9.Thm_Formalism_MainNotions_G_GLWeightTheory_binomialFunctions_window_indicator
-- name    : Formalism.MainNotions.G.GLWeightTheory.binomialFunctions_window_indicator
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:33:21.40913+00:00
-- url     : https://prove2.me/theorems/20d92fb7-8ef6-59dd-b8a3-9030aa18e40f
-- title:
--   GLWeight Theory: binomial Functions window indicator
-- statement:
--   The GLWeight Theory construction uses the binomial Functions window indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L43-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntryRestrictionMem.lean#L43-L83

import Definitions.hex_18.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LaurentDegreesSubstitutionSubset
import Definitions.hex_b9.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntryRestrictionMem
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

theorem Formalism.MainNotions.G.GLWeightTheory.binomialFunctions_window_indicator (w0 : ℤ) (B : ℕ) : ∃ f ∈ binomialFunctions, ∀ w : ℤ, -(B : ℤ) ≤ w → w ≤ B →
    f w = if w = w0 then 1 else 0 := by sorry
