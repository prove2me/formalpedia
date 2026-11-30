-- Prove2me | Theorems.hex_45.hex_27.Thm_Formalism_MainNotions_G_GLWeightTheory_cr_quot_rel
-- name    : Formalism.MainNotions.G.GLWeightTheory.cr_quot_rel
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:37:25.11915+00:00
-- url     : https://prove2.me/theorems/4527c377-2bb7-450b-866a-e8b7eda42fac
-- title:
--   GLWeight Theory: cr quot rel
-- statement:
--   The GLWeight Theory construction uses the cr quot rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirIsotypicNoHigherWeight.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CasimirIsotypicNoHigherWeight.lean#L20-L26

import Definitions.hex_4e.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicComponentLeLowerWeights
import Definitions.hex_a5.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CrAevalStable
import Definitions.hex_a5.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirIsotypicNoHigherWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.cr_quot_rel (E : GLOps n K V) (hR : SatisfiesGLRelations E) (Z : Submodule K V) (hZ : IsStableUnderOperators E Z) :
    SatisfiesGLRelations (cr_quot E Z hZ) := by sorry
