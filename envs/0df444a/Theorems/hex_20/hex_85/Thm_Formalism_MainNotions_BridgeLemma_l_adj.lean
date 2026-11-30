-- Prove2me | Theorems.hex_20.hex_85.Thm_Formalism_MainNotions_BridgeLemma_l_adj
-- name    : Formalism.MainNotions.BridgeLemma.l_adj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:51:33.510918+00:00
-- url     : https://prove2.me/theorems/2085d912-6587-536b-b53c-c0e9f5961cce
-- title:
--   Bridge Lemma: l adj
-- statement:
--   The Bridge Lemma construction uses the l adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L70-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/LadjFrame.lean#L70-L78

import Definitions.hex_ee.hex_cb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdLiftDef
import Definitions.hex_7c.hex_72.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_LadjFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat NumberField Module

theorem Formalism.MainNotions.BridgeLemma.l_adj : IntegralAdjointUnimodular := by sorry
