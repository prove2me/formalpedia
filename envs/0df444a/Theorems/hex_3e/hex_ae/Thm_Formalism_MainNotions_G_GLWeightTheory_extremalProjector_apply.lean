-- Prove2me | Theorems.hex_3e.hex_ae.Thm_Formalism_MainNotions_G_GLWeightTheory_extremalProjector_apply
-- name    : Formalism.MainNotions.G.GLWeightTheory.extremalProjector_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:40:57.905239+00:00
-- url     : https://prove2.me/theorems/3eae2828-adb1-44bd-9f1f-6eaa3266f1f7
-- title:
--   GLWeight Theory: extremal Projector apply
-- statement:
--   The GLWeight Theory construction uses the extremal Projector apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L235-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CommutatorTripleProductLeibniz.lean#L235-L241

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

theorem Formalism.MainNotions.G.GLWeightTheory.extremalProjector_apply (E : GLOps n K V) (c : Fin n) (L : ℕ) (u : V) :
    extremalProjector E c L u = ∑ q ∈ range (L + 1), extremalProjectorCoeff K c.val q • casimirPower E c (Iio c) q u := by sorry
