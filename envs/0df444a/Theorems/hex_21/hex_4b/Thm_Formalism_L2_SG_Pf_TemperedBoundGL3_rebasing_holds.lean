-- Prove2me | Theorems.hex_21.hex_4b.Thm_Formalism_L2_SG_Pf_TemperedBoundGL3_rebasing_holds
-- name    : Formalism.L2.SG.Pf.TemperedBoundGL3.rebasing_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:27:16.014695+00:00
-- url     : https://prove2.me/theorems/214bb8cf-d108-43f6-bba2-89cf66720d52
-- title:
--   Tempered Bound GL3: rebasing holds
-- statement:
--   The Tempered Bound GL3 construction uses the rebasing holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RebasingHolds.lean#L14-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/RebasingHolds.lean#L14-L18

import Mathlib
import Definitions.hex_1c.hex_e2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SumFilterSmul
import Definitions.hex_da.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_UniPart
import Definitions.hex_f7.hex_f8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_ImportsAlt
import Definitions.hex_62.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_RebasingHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TemperedBoundGL3
open Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0 Formalism.HermitianLattices.Ext.L3.WA

theorem Formalism.L2.SG.Pf.TemperedBoundGL3.rebasing_holds : G3.Rebase := by sorry
