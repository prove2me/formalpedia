-- Prove2me | Theorems.hex_04.hex_df.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_bound_of_maps
-- name    : Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_maps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:58:55.049127+00:00
-- url     : https://prove2.me/theorems/04df8fff-1d4e-5067-8edd-5dac14dece7a
-- title:
--   Pf: cloud bound of maps
-- statement:
--   The Pf construction uses the cloud bound of maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsBasis.lean#L106-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsBasis.lean#L106-L107

import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Definitions.hex_ab.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatRetract
import Definitions.hex_a3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.cloud_bound_of_maps (hC : RestCloudMaps) (hBP : BePerfect) (hD3 : DualHeightBasis) (hW : WeylV) : CloudWeightLowerBound := by sorry
