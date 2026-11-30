-- Prove2me | Theorems.hex_0b.hex_15.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_fraction_field_charZero_prime
-- name    : Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_charZero_prime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:40:24.496348+00:00
-- url     : https://prove2.me/theorems/0b15ca7a-3098-588f-b730-4f4a5c7a80e9
-- title:
--   GLWeight Theory: dvr fraction field char Zero prime
-- statement:
--   The GLWeight Theory construction uses the dvr fraction field char Zero prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DvrFractionFieldCharZeroPrime.lean#L41-L47

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_7b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DvrFractionFieldCharZeroPrime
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
variable {p : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.G.GLWeightTheory.dvr_fraction_field_charZero_prime (S : UniformizedDVR p O) (hp : p.Prime) : CharZero (KK O) := by sorry
