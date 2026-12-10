-- Prove2me | Theorems.hex_1e.hex_92.Thm_Formalism_MainNotions_TestSideCounting_stmtE_of_TenNS
-- name    : Formalism.MainNotions.TestSideCounting.stmtE_of_TenNS
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T05:44:56.896281+00:00
-- url     : https://prove2.me/theorems/1e920dd6-3a82-5894-bb12-bd184fa2c443
-- title:
--   Test Side Counting: stmt E of Ten NS
-- statement:
--   The Test Side Counting construction uses the stmt E of Ten NS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear.lean#L24-L26

import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Definitions.hex_44.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ScaleZeroIff
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Definitions.hex_9b.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestXiPOfNS
import Definitions.hex_1d.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear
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
open Formalism.MainNotions.Pf14

theorem Formalism.MainNotions.TestSideCounting.stmtE_of_TenNS (hT : TenOp) (D : Formalism.BasicNotions.D7)
    (h : ∀ CLa Ck Crk Cdeg : ℝ, RestNS D CLa Ck Crk Cdeg 26 2 24 60) : tableLineDegreeFive.ClosedFormOfAdmitted D := by sorry
