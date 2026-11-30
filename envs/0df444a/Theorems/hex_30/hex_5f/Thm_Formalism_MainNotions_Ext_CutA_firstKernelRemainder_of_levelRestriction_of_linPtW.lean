-- Prove2me | Theorems.hex_30.hex_5f.Thm_Formalism_MainNotions_Ext_CutA_firstKernelRemainder_of_levelRestriction_of_linPtW
-- name    : Formalism.MainNotions.Ext.CutA.firstKernelRemainder_of_levelRestriction_of_linPtW
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:27:11.974134+00:00
-- url     : https://prove2.me/theorems/305f48ca-e7cc-5c40-8073-bb02602e65e8
-- title:
--   Cut A: first Kernel Remainder of level Restriction of lin Pt W
-- statement:
--   The Cut A construction uses the first Kernel Remainder of level Restriction of lin Pt W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FirstKernelRemainderOfLevelRestrictionOfLinPtW.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/FirstKernelRemainderOfLevelRestrictionOfLinPtW.lean#L8-L24

import Definitions.hex_b3.hex_8c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawAlt
import Definitions.hex_ec.hex_96.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_CoefWfZero
import Definitions.hex_40.hex_0c.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FirstKernelRemainderOfLevelRestrictionOfLinPtW
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.GL3r7 Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.CutA.firstKernelRemainder_of_levelRestriction_of_linPtW (HK : LevelRestrictionOfGroupLaw) (HL : LinPtW) (D : D7) : StatementFirstKernelRemainder D := by sorry
