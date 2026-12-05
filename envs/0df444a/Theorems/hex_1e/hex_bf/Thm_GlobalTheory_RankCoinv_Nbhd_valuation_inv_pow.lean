-- Prove2me | Theorems.hex_1e.hex_bf.Thm_GlobalTheory_RankCoinv_Nbhd_valuation_inv_pow
-- name    : GlobalTheory.RankCoinv.Nbhd.valuation_inv_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T22:49:16.293474+00:00
-- url     : https://prove2.me/theorems/1ebf8a80-1bc3-565d-ba6b-e6a04341b6e6
-- title:
--   Nbhd: valuation inv pow
-- statement:
--   The Nbhd construction uses the valuation inv pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowRankBoxFunctionStable.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LowRankBoxFunctionStable.lean#L28-L30

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a2.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientIntegralRowReductionStatement
import Definitions.hex_5a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRankNormalFormStatement
import Definitions.hex_61.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRightInverseNormalizationStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionTwistedCoinvariantRankStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_0c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.RankCoinv GlobalTheory.RankCoinv.Nbhd
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.RankCoinv.Nbhd.valuation_inv_pow (ϖ : kˣ) (c : ℕ) :
    valuation k (((ϖ ^ c)⁻¹ : kˣ) : k) = (valuation k (ϖ : k))⁻¹ ^ c := by sorry
