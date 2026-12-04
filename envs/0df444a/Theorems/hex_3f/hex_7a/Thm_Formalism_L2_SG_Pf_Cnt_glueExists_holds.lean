-- Prove2me | Theorems.hex_3f.hex_7a.Thm_Formalism_L2_SG_Pf_Cnt_glueExists_holds
-- name    : Formalism.L2.SG.Pf.Cnt.glueExists_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:02.241802+00:00
-- url     : https://prove2.me/theorems/3f7ae2a8-1d6d-4b3c-b18e-0899cc2011ba
-- title:
--   Cnt: glue Exists holds
-- statement:
--   The Cnt construction uses the glue Exists holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GlueExistsHolds.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/GlueExistsHolds.lean#L8-L9

import Mathlib
import Definitions.hex_f3.hex_28.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsOfLast
import Definitions.hex_c8.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NormUnits
import Definitions.hex_6a.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_GlueExistsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
variable [Fact Formalism.HermitianLattices.Ext.L3.HermRepUnram]

theorem Formalism.L2.SG.Pf.Cnt.glueExists_holds : GlueExists := by sorry
