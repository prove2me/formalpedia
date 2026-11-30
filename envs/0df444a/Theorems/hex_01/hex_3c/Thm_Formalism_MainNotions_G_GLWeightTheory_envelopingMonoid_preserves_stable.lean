-- Prove2me | Theorems.hex_01.hex_3c.Thm_Formalism_MainNotions_G_GLWeightTheory_envelopingMonoid_preserves_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.envelopingMonoid_preserves_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:05.474045+00:00
-- url     : https://prove2.me/theorems/013cf111-b089-50e8-ab62-55d78e1e1670
-- title:
--   GLWeight Theory: enveloping Monoid preserves stable
-- statement:
--   The GLWeight Theory construction uses the enveloping Monoid preserves stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L83-L91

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
variable {E}

theorem Formalism.MainNotions.G.GLWeightTheory.envelopingMonoid_preserves_stable {T : Submodule K V} (hT : IsStableUnderOperators E T) {u : Module.End K V} (hu : u ∈ Umon E) {x : V}
    (hx : x ∈ T) : u x ∈ T := by sorry
