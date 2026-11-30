-- Prove2me | Theorems.hex_00.hex_eb.Thm_Formalism_MainNotions_G_GLWeightTheory_list_prod_preserves_stable_alt
-- name    : Formalism.MainNotions.G.GLWeightTheory.list_prod_preserves_stable_alt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:37:32.134159+00:00
-- url     : https://prove2.me/theorems/00ebbd7a-38e8-53c5-963b-51eba42d03ab
-- title:
--   GLWeight Theory: list prod preserves stable alt
-- statement:
--   The GLWeight Theory construction uses the list prod preserves stable alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L109-L115

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
variable {E}

theorem Formalism.MainNotions.G.GLWeightTheory.list_prod_preserves_stable_alt {W : Submodule K V} (L : List (Module.End K V)) (h : ∀ f ∈ L, ∀ x ∈ W, f x ∈ W) {x : V}
    (hx : x ∈ W) : L.prod x ∈ W := by sorry
