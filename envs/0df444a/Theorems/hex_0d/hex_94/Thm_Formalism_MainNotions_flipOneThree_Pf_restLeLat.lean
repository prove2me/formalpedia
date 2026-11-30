-- Prove2me | Theorems.hex_0d.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_restLeLat
-- name    : Formalism.MainNotions.flipOneThree.Pf.restLeLat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:54.725444+00:00
-- url     : https://prove2.me/theorems/0d94a34a-46de-52e3-891b-9f0dc4338090
-- title:
--   Pf: rest Le Lat
-- statement:
--   The Pf construction uses the rest Le Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestTensor.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/RestTensor.lean#L10-L15

import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Definitions.hex_72.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestTensor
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

theorem Formalism.MainNotions.flipOneThree.Pf.restLeLat : RestLeLat := by sorry
