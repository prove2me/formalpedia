-- Prove2me | Theorems.hex_0f.hex_b7.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_maps_isotypic
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_maps_isotypic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:37:34.45184+00:00
-- url     : https://prove2.me/theorems/0fb7aa45-85da-5568-b490-9eeadde9c502
-- title:
--   GLWeight Theory: equivariant maps isotypic
-- statement:
--   The GLWeight Theory construction uses the equivariant maps isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L39-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L39-L53

import Definitions.hex_6f.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_HomLatticeDividedPowerStable
import Definitions.hex_73.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionRangeTrivial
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

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_maps_isotypic (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T)
    (mu : Fin n → ℤ) : ∀ x ∈ isoSub E mu, T x ∈ isoSub E' mu := by sorry
