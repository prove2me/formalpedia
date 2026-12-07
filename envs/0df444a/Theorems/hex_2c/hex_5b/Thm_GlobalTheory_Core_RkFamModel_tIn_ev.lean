-- Prove2me | Theorems.hex_2c.hex_5b.Thm_GlobalTheory_Core_RkFamModel_tIn_ev
-- name    : GlobalTheory.Core.RkFamModel.tIn_ev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:38:50.320827+00:00
-- url     : https://prove2.me/theorems/2c5b4ae3-d59b-5f59-a015-b40637baf9fb
-- title:
--   Rk Fam Model: t In ev
-- statement:
--   The Rk Fam Model construction uses the t In ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L298-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean#L298-L314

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
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.RkFamModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ GlobalTheory.Core.Rk NumberField Module

theorem GlobalTheory.Core.RkFamModel.tIn_ev (D : R0.A → D7) (hm : ∀ t, (D t).R.m = 2) (v : ∀ t, (D t).what₂.Word) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ CR CT : ℝ, ∀ x, 1 ≤ x → ∀ t, TIn (D t) (v t) (CR * x ^ ε) (CT * (D t).R.m * x ^ ε) := by sorry
