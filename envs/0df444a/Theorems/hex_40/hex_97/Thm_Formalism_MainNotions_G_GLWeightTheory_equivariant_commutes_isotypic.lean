-- Prove2me | Theorems.hex_40.hex_97.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_commutes_isotypic
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_commutes_isotypic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:03:39.414634+00:00
-- url     : https://prove2.me/theorems/4097d724-7e0f-5b77-95a0-be050be50154
-- title:
--   GLWeight Theory: equivariant commutes isotypic
-- statement:
--   The GLWeight Theory construction uses the equivariant commutes isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L318-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L318-L333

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

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_commutes_isotypic (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : EquivariantCommutesInvariantProjection := by sorry
