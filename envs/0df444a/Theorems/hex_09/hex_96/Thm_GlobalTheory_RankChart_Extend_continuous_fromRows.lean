-- Prove2me | Theorems.hex_09.hex_96.Thm_GlobalTheory_RankChart_Extend_continuous_fromRows
-- name    : GlobalTheory.RankChart.Extend.continuous_fromRows
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:59:55.515309+00:00
-- url     : https://prove2.me/theorems/0996a314-bdaf-59f3-bdab-3ca06edfbf1e
-- title:
--   Extend: continuous from Rows
-- statement:
--   The Extend construction uses the continuous from Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L98-L103

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_2e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearGLTransposeMul
import Definitions.hex_b0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankChartStackDecomposition
import Definitions.hex_72.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroMinorOfRank
import Definitions.hex_a7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBoxIndicatorRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.FullRankCoinv
noncomputable section
open GlobalTheory GlobalTheory.RankChart GlobalTheory.RankChart.Extend
open ValuativeRel GlobalTheory.LocMod.Inhab

theorem GlobalTheory.RankChart.Extend.continuous_fromRows {k R T D : Type} [TopologicalSpace k] :
    Continuous fun p : Matrix R D k × Matrix T D k => Matrix.fromRows p.1 p.2 := by sorry
