-- Prove2me | Theorems.hex_11.hex_28.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_submodules_span_top
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_submodules_span_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:06:59.675887+00:00
-- url     : https://prove2.me/theorems/112853fe-615e-49eb-8856-9e390c5d1132
-- title:
--   GLWeight Theory: isotypic submodules span top
-- statement:
--   The GLWeight Theory construction uses the isotypic submodules span top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L90-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/InvariantProjectionRangeTrivial.lean#L90-L144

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

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_submodules_span_top (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : IsotypicSubmodulesSpanTop := by sorry
