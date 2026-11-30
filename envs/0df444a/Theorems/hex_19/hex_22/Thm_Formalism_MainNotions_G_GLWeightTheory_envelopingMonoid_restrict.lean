-- Prove2me | Theorems.hex_19.hex_22.Thm_Formalism_MainNotions_G_GLWeightTheory_envelopingMonoid_restrict
-- name    : Formalism.MainNotions.G.GLWeightTheory.envelopingMonoid_restrict
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:12.204008+00:00
-- url     : https://prove2.me/theorems/1922828c-b264-5a28-bf43-1cf67bc70ef7
-- title:
--   GLWeight Theory: enveloping Monoid restrict
-- statement:
--   The GLWeight Theory construction uses the enveloping Monoid restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L107-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantKillsCyclicOfZero.lean#L107-L118

import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.envelopingMonoid_restrict (E : GLOps n K V) (L : Submodule K V) (hL : IsSubrepresentation E L) {u : Module.End K V} (hu : u ∈ Umon E) :
    ∃ uL ∈ Umon (restrictRepresentation E L hL), ∀ y : L, ((uL y : L) : V) = u (y : V) := by sorry
