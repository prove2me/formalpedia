-- Prove2me | Theorems.hex_2f.hex_cf.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_map_cyclicSubmodule
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_map_cyclicSubmodule
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:36:30.894118+00:00
-- url     : https://prove2.me/theorems/2fcff4e8-7695-550a-bba9-25fa503c3f06
-- title:
--   GLWeight Theory: equivariant map cyclic Submodule
-- statement:
--   The GLWeight Theory construction uses the equivariant map cyclic Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L83-L95

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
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

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_map_cyclicSubmodule (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T) (v : V) :
    (cyclicSubmodule E v).map T = cyclicSubmodule E' (T v) := by sorry
