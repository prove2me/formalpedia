-- Prove2me | Theorems.hex_0b.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_rho_upper_bound_small_depth
-- name    : Formalism.MainNotions.flipOneThree.Pf.rho_upper_bound_small_depth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:58.824485+00:00
-- url     : https://prove2.me/theorems/0bbc5b7b-179f-588a-a6d5-59ad8b4b3a54
-- title:
--   Pf: rho upper bound small depth
-- statement:
--   The Pf construction uses the rho upper bound small depth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L319-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RhoUpperBoundSmallDepth.lean#L319-L320

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems

theorem Formalism.MainNotions.flipOneThree.Pf.rho_upper_bound_small_depth : RhoUpperBoundSmallDepth := by sorry
