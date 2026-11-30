-- Prove2me | Theorems.hex_0f.hex_57.Thm_Formalism_MainNotions_G_rho_le_rhoB
-- name    : Formalism.MainNotions.G.rho_le_rhoB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T17:29:10.515387+00:00
-- url     : https://prove2.me/theorems/0f578c42-232c-46a9-bbae-bc7e821e6205
-- title:
--   G: rho le rho B
-- statement:
--   The G construction uses the rho le rho B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/IsResidueClassZero.lean#L68-L77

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

theorem Formalism.MainNotions.G.rho_le_rhoB (D : D7) (K : Consts) (s : Scale) (hr : 0 ≤ K.rho) (hLa : 0 ≤ La K s) (h : CbLarge K s) :
    rho D K s ≤ rhoB D K s := by sorry
