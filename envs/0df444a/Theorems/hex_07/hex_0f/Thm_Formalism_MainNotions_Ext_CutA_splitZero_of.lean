-- Prove2me | Theorems.hex_07.hex_0f.Thm_Formalism_MainNotions_Ext_CutA_splitZero_of
-- name    : Formalism.MainNotions.Ext.CutA.splitZero_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:24:21.359128+00:00
-- url     : https://prove2.me/theorems/070f4de9-e4a7-53cd-816f-76fdb3cf1351
-- title:
--   Cut A: split Zero of
-- statement:
--   The Cut A construction uses the split Zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/SplitZeroOf.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/SplitZeroOf.lean#L25-L32

import Definitions.hex_16.hex_b8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNorm
import Definitions.hex_be.hex_af.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhIsotropicOf
import Definitions.hex_ee.hex_24.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_SplitZeroOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext

theorem Formalism.MainNotions.Ext.CutA.splitZero_of (H : SplitZeroG) (D : D7) (hsp : OkpSplit D) (he : endInt D) (ha : addInt D) (hn : phNorm D)
    (hb : beConj D) (hB : beBiadd D) : splitZero D := by sorry
