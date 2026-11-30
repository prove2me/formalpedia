-- Prove2me | Theorems.hex_17.hex_48.Thm_Formalism_MainNotions_G_GLWeightTheory_generatedSubmodule_isStable
-- name    : Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_isStable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:31:11.571902+00:00
-- url     : https://prove2.me/theorems/17487017-0d97-52be-98be-bf6cc483a627
-- title:
--   GLWeight Theory: generated Submodule is Stable
-- statement:
--   The GLWeight Theory construction uses the generated Submodule is Stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L73-L79

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)

theorem Formalism.MainNotions.G.GLWeightTheory.generatedSubmodule_isStable (x : V) : IsStableUnderOperators E (generatedSubmodule E x) := by sorry
