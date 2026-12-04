-- Prove2me | Theorems.hex_2e.hex_f3.Thm_GlobalTheory_Core_Rk_GapOfNodes_harishChandraNodesFarApart_of_cubic_node_gap
-- name    : GlobalTheory.Core.Rk.GapOfNodes.harishChandraNodesFarApart_of_cubic_node_gap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T16:34:04.385627+00:00
-- url     : https://prove2.me/theorems/2ef3382b-9c61-5751-a08a-e9b95b8631ca
-- title:
--   Gap Of Nodes: harish Chandra Nodes Far Apart of cubic node gap
-- statement:
--   The Gap Of Nodes construction uses the harish Chandra Nodes Far Apart of cubic node gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HarishChandraNodesFarApartOfCubicNodeGap.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HarishChandraNodesFarApartOfCubicNodeGap.lean#L10-L25

import Mathlib
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HarishChandraNodesFarApartOfCubicNodeGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.GapOfNodes

theorem GlobalTheory.Core.Rk.GapOfNodes.harishChandraNodesFarApart_of_cubic_node_gap : ∀ D : D7, D.NodeGap (4 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 3 + 2 * D.R.t + 6) →
    GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction.NodeGap D := by sorry
