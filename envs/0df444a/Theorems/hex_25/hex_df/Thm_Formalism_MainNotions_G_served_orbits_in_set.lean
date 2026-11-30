-- Prove2me | Theorems.hex_25.hex_df.Thm_Formalism_MainNotions_G_served_orbits_in_set
-- name    : Formalism.MainNotions.G.served_orbits_in_set
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:32:06.687184+00:00
-- url     : https://prove2.me/theorems/25df0f50-00b4-4bd8-9440-4ca9a316ce07
-- title:
--   G: served orbits in set
-- statement:
--   The G construction uses the served orbits in set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L298-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L298-L303

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_00.hex_2f.Def_Formalism_LocalRingCardinality_DataGatTies
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_b5.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_DataGChain
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.G.served_orbits_in_set (X : Inst D L) (K : Consts) (a b : HH D → ℤ) : ServedOrbitsContained X K a b := by sorry
