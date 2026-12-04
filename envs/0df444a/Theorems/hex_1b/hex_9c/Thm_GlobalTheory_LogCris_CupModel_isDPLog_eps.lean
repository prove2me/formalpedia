-- Prove2me | Theorems.hex_1b.hex_9c.Thm_GlobalTheory_LogCris_CupModel_isDPLog_eps
-- name    : GlobalTheory.LogCris.CupModel.isDPLog_eps
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:04.252333+00:00
-- url     : https://prove2.me/theorems/1b9caf84-01ef-55bd-9860-2874a1010a20
-- title:
--   Cup Model: is DPLog eps
-- statement:
--   The Cup Model construction uses the is DPLog eps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FirstChernClassMemHodgeFiltration.lean#L32-L46

import Mathlib
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_08.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FirstChernClassMemHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
open GlobalTheory GlobalTheory.LogCris GlobalTheory.LogCris.CupModel

theorem GlobalTheory.LogCris.CupModel.isDPLog_eps : IsDPLog Ex.δJ (1 + DualNumber.eps) DualNumber.eps := by sorry
