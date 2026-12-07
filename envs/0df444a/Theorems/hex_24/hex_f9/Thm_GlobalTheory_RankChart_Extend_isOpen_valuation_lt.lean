-- Prove2me | Theorems.hex_24.hex_f9.Thm_GlobalTheory_RankChart_Extend_isOpen_valuation_lt
-- name    : GlobalTheory.RankChart.Extend.isOpen_valuation_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:55:34.973373+00:00
-- url     : https://prove2.me/theorems/24f97c78-419a-5a98-aef6-0ba0f268a83e
-- title:
--   Extend: is Open valuation lt
-- statement:
--   The Extend construction uses the is Open valuation lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FullRankBoxIndicatorRepresentation.lean#L16-L24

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RankChart.Extend.isOpen_valuation_lt (b : kˣ) : IsOpen {x : k | valuation k x < valuation k (b : k)} := by sorry
