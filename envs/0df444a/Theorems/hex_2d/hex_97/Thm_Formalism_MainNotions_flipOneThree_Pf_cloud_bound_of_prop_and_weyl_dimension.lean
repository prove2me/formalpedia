-- Prove2me | Theorems.hex_2d.hex_97.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_bound_of_prop_and_weyl_dimension
-- name    : Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_prop_and_weyl_dimension
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:07:09.841127+00:00
-- url     : https://prove2.me/theorems/2d97e33f-0d82-484d-bbd6-000ffd74d127
-- title:
--   Pf: cloud bound of prop and weyl dimension
-- statement:
--   The Pf construction uses the cloud bound of prop and weyl dimension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L216-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudBoundOfPropAndWeylDimension.lean#L216-L323

import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_a1.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudBoundOfPropAndWeylDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_prop_and_weyl_dimension (hP : CloudLowerBoundWeyl) (hW : WeylV) : CloudWeightLowerBound := by sorry
