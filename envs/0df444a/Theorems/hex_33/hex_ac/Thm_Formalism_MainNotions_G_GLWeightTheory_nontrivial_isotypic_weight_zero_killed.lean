-- Prove2me | Theorems.hex_33.hex_ac.Thm_Formalism_MainNotions_G_GLWeightTheory_nontrivial_isotypic_weight_zero_killed
-- name    : Formalism.MainNotions.G.GLWeightTheory.nontrivial_isotypic_weight_zero_killed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:17.970131+00:00
-- url     : https://prove2.me/theorems/33ac5248-48e6-486c-8339-cc89a155fcab
-- title:
--   GLWeight Theory: nontrivial isotypic weight zero killed
-- statement:
--   The GLWeight Theory construction uses the nontrivial isotypic weight zero killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L240-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L240-L267

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.nontrivial_isotypic_weight_zero_killed {E : GLOps n K V} (hE : IsGLRep E) (hs : OperatorsShiftWeightsByRoots E) : NontrivialIsotypicWeightZeroKilled E := by sorry
