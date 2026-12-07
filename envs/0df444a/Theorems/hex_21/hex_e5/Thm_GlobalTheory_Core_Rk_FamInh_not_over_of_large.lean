-- Prove2me | Theorems.hex_21.hex_e5.Thm_GlobalTheory_Core_Rk_FamInh_not_over_of_large
-- name    : GlobalTheory.Core.Rk.FamInh.not_over_of_large
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:14:50.10388+00:00
-- url     : https://prove2.me/theorems/21e57dbe-1408-578c-ba50-14d5e1d0652f
-- title:
--   Fam Inh: not over of large
-- statement:
--   The Fam Inh construction uses the not over of large property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L367-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RankConditionRankOneIffEqZero.lean#L367-L382

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
open GlobalTheory.Core.Rk.FamInh
variable (p : LvP)

theorem GlobalTheory.Core.Rk.FamInh.not_over_of_large {ε : ℝ} (hε : ε < 1) (q : ℝ → LvP) (hq : ∀ x, Real.exp x < (q x).T) :
    ¬ (fam p (fun _ => 0) 1).RKRoomOver (fun x => cls (q x) 0 1 x) ε := by sorry
