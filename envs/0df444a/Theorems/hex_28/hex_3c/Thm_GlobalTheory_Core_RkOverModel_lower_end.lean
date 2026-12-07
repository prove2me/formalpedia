-- Prove2me | Theorems.hex_28.hex_3c.Thm_GlobalTheory_Core_RkOverModel_lower_end
-- name    : GlobalTheory.Core.RkOverModel.lower_end
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:37:24.833179+00:00
-- url     : https://prove2.me/theorems/283c7a9f-6194-52dc-bc5e-12034110447b
-- title:
--   Rk Over Model: lower end
-- statement:
--   The Rk Over Model construction uses the lower end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L398-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L398-L410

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

theorem GlobalTheory.Core.RkOverModel.lower_end (p : LvP) (q : ℝ → LvP) (hq : ∀ x, Real.exp x < (q x).T) {ε : ℝ} (hε : ε < 1 / 52) :
    ¬ (famQ q).RKWeakOver (cls p 0 1) ε := by sorry
