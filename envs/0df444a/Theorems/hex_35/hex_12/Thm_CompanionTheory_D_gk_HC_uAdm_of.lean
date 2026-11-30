-- Prove2me | Theorems.hex_35.hex_12.Thm_CompanionTheory_D_gk_HC_uAdm_of
-- name    : CompanionTheory.D.gk.HC.uAdm_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T16:43:33.776897+00:00
-- url     : https://prove2.me/theorems/35125190-ab3b-5a95-815f-06e81009de0d
-- title:
--   HC: u Adm of
-- statement:
--   The HC construction uses the u Adm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/KSpanFinB.lean#L44-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/KSpanFinB.lean#L44-L125

import Definitions.hex_cc.hex_bd.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SecondDerivativeHolds
import Definitions.hex_12.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_KSpanFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS

theorem CompanionTheory.D.gk.HC.uAdm_of (hK : KFSm) : UAdm := by sorry
