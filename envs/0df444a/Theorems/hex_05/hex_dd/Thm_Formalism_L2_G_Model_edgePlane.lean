-- Prove2me | Theorems.hex_05.hex_dd.Thm_Formalism_L2_G_Model_edgePlane
-- name    : Formalism.L2.G.Model.edgePlane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:40:35.072538+00:00
-- url     : https://prove2.me/theorems/05ddddb8-3fcb-59c6-84cb-ab589928fc03
-- title:
--   Model: edge Plane
-- statement:
--   The Model construction uses the edge Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/EdgePlane.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/EdgePlane.lean#L5-L5

import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Definitions.hex_77.hex_79.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_EdgePlane
import Theorems.hex_cc.hex_18.Thm_Formalism_MainNotions_Pf14_edgePlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model

theorem Formalism.L2.G.Model.edgePlane : Formalism.MainNotions.G.EdgePlane := by sorry
