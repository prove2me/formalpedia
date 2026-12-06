-- Prove2me | Theorems.hex_26.hex_16.Thm_Formalism_MainNotions_TestSideCounting_stmtE_of_rests
-- name    : Formalism.MainNotions.TestSideCounting.stmtE_of_rests
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T14:35:09.217527+00:00
-- url     : https://prove2.me/theorems/26165943-e45f-5581-8a77-136a3c404193
-- title:
--   Test Side Counting: stmt E of rests
-- statement:
--   The Test Side Counting construction uses the stmt E of rests property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Closed.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/Closed.lean#L49-L55

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.stmtE_of_rests (D : Formalism.BasicNotions.D7)
    (h : ∀ CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18 : ℝ,
      RestCloudB D CLa Ck Crk Cdeg ∧ RestFlat D CLa Ck Crk Cdeg CLa' CD Csz CH CE C6 C18) : tableLineDegreeFive.ClosedFormOfAdmitted D := by sorry
