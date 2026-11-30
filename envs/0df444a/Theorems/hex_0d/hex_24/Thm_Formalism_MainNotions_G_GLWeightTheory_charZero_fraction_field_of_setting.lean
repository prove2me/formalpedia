-- Prove2me | Theorems.hex_0d.hex_24.Thm_Formalism_MainNotions_G_GLWeightTheory_charZero_fraction_field_of_setting
-- name    : Formalism.MainNotions.G.GLWeightTheory.charZero_fraction_field_of_setting
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:36.882482+00:00
-- url     : https://prove2.me/theorems/0d24162c-4869-4b5b-a976-19672d474ff7
-- title:
--   GLWeight Theory: char Zero fraction field of setting
-- statement:
--   The GLWeight Theory construction uses the char Zero fraction field of setting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/CyclicSubmoduleIsSubrepresentation.lean#L11-L32

import Definitions.hex_68.hex_91.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_OperatorsKillInvariantProjection
import Definitions.hex_4f.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CyclicSubmoduleIsSubrepresentation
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

theorem Formalism.MainNotions.G.GLWeightTheory.charZero_fraction_field_of_setting {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (S : UniformizedDVR p O) (hp : p.Prime) : CharZero (KK O) := by sorry
