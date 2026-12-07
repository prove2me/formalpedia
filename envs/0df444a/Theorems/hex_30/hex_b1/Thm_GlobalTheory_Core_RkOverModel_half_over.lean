-- Prove2me | Theorems.hex_30.hex_b1.Thm_GlobalTheory_Core_RkOverModel_half_over
-- name    : GlobalTheory.Core.RkOverModel.half_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:38:01.75614+00:00
-- url     : https://prove2.me/theorems/30b183da-1ba3-5e28-88da-379f1416650c
-- title:
--   Rk Over Model: half over
-- statement:
--   The Rk Over Model construction uses the half over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L464-L478
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L464-L478

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_17.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HypOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkOverModel
open Formalism.BasicNotions GlobalTheory.Core.Rk GlobalTheory.Core.Rk.FamInh

theorem GlobalTheory.Core.RkOverModel.half_over (p p' : LvP) {ε : ℝ} (hε : 0 < ε) :
    (fam p (fun _ => 0) 0).RKWeakOver (clsN p' fun _ => 1) ε ∧ ¬ (fam p (fun _ => 0) 0).RKRoomOver (clsN p' fun _ => 1) ε := by sorry
