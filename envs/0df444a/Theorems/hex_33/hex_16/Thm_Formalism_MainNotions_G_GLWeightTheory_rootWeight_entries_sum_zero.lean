-- Prove2me | Theorems.hex_33.hex_16.Thm_Formalism_MainNotions_G_GLWeightTheory_rootWeight_entries_sum_zero
-- name    : Formalism.MainNotions.G.GLWeightTheory.rootWeight_entries_sum_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:32:36.078051+00:00
-- url     : https://prove2.me/theorems/3316671b-f3fa-5dbb-8c3c-1c0b2cf92149
-- title:
--   GLWeight Theory: root Weight entries sum zero
-- statement:
--   The GLWeight Theory construction uses the root Weight entries sum zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L202-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L202-L203

import Definitions.hex_64.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DegreeZeroWeightsBounded
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.rootWeight_entries_sum_zero (a b : Fin n) : ∑ x, rootW a b x = 0 := by sorry
