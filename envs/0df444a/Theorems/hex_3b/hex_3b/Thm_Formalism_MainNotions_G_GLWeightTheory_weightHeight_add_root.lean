-- Prove2me | Theorems.hex_3b.hex_3b.Thm_Formalism_MainNotions_G_GLWeightTheory_weightHeight_add_root
-- name    : Formalism.MainNotions.G.GLWeightTheory.weightHeight_add_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:43:46.954904+00:00
-- url     : https://prove2.me/theorems/3b3ba03c-6613-55f6-aad2-17e8b4c11191
-- title:
--   GLWeight Theory: weight Height add root
-- statement:
--   The GLWeight Theory construction uses the weight Height add root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L226-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LagrangeProjectorPreservesStable.lean#L226-L229

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_3e.hex_68.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsotypicStableUnderOperators
import Definitions.hex_f9.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LagrangeProjectorPreservesStable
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
variable {n : ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.weightHeight_add_root (mu : Fin n → ℤ) (a b : Fin n) :
    weightHeight (mu + rootW a b) = weightHeight mu + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) := by sorry
