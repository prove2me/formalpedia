-- Prove2me | Theorems.hex_3d.hex_12.Thm_Formalism_MainNotions_flipOneThree_Pf_thrLP_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.thrLP_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:23.112413+00:00
-- url     : https://prove2.me/theorems/3d120d0a-4a3b-58ac-b210-d61de3003024
-- title:
--   Pf: thr LP of
-- statement:
--   The Pf construction uses the thr LP of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThrLPOf.lean#L14-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ThrLPOf.lean#L14-L38

import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec
import Definitions.hex_8d.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_OddTops
import Definitions.hex_35.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThrLPOf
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

theorem Formalism.MainNotions.flipOneThree.Pf.thrLP_of (hO : RestOddTops) (K : Cst) (hK : K.Pos) : TransportedAlt K (FactsLP K) := by sorry
