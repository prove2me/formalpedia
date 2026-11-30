-- Prove2me | Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_sum_bound_of_maps_splitting
-- name    : Formalism.MainNotions.flipOneThree.Pf.rho_sum_bound_of_maps_splitting
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:57.526066+00:00
-- url     : https://prove2.me/theorems/338d4c8c-50d1-5524-ab35-edbb81ca72e6
-- title:
--   Pf: rho sum bound of maps splitting
-- statement:
--   The Pf construction uses the rho sum bound of maps splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L88-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoSumBoundOfMapsSplitting.lean#L88-L210

import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Definitions.hex_c8.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoSumBoundOfMapsSplitting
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.rho_sum_bound_of_maps_splitting (hM : RhoSumLatticeMaps) (hBS : BlockSplit) : RhoSumLowerBoundEdge := by sorry
