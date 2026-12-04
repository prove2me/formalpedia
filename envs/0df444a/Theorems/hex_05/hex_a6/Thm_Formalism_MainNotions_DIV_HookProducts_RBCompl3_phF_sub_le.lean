-- Prove2me | Theorems.hex_05.hex_a6.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_phF_sub_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.phF_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:08.464669+00:00
-- url     : https://prove2.me/theorems/05a63c19-910b-51f1-8527-d7935fae367b
-- title:
--   RBCompl3: ph F sub le
-- statement:
--   The RBCompl3 construction uses the ph F sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AbsPhFSubLeOfLe.lean#L10-L22

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.phF_sub_le {y y' : ℝ} (hy : 0 < y) (hy' : 0 < y') :
    phF y - phF y' ≤ (y - y') * Real.log y := by sorry
