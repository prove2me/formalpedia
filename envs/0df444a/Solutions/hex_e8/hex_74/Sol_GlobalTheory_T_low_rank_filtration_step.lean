-- Prove2me | solution 1 for GlobalTheory.T.low_rank_filtration_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:24.453586+00:00
-- url     : https://prove2.me/submissions/bdde1231-5b58-46a5-83d1-3e4bee20172f

import Mathlib
import Definitions.hex_d2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankFiltrationStep
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecompositionStatement
import Definitions.hex_2c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenRankGeStatement
import Definitions.hex_80.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankBoxFunctionStableStatement
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_2a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowRankFiltrationStepStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_72.hex_a5.Thm_GlobalTheory_RankCoinv_mem_lowRank_succ_sup_twistSpan_of_mem_lowRank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ), GlobalTheory.SplitFlip.IsUnif ϖ → ∀ (ν β : kˣ →* ℂˣ), (∀ x, ‖(ν x : ℂ)‖ = 1) → ν ϖ ≠ 1 → ∀ (r : ℕ), r < Fintype.card A → ∀ Φ ∈ (GlobalTheory.RankCoinv.lowRank r : Submodule ℂ (Matrix A D k → ℂ)), Φ ∈ GlobalTheory.RankCoinv.lowRank (r + 1) ⊔ GlobalTheory.RankCoinv.twistSpan ν β := by
  first | exact @GlobalTheory.RankCoinv.mem_lowRank_succ_sup_twistSpan_of_mem_lowRank | exact GlobalTheory.RankCoinv.mem_lowRank_succ_sup_twistSpan_of_mem_lowRank | (intros; apply GlobalTheory.RankCoinv.mem_lowRank_succ_sup_twistSpan_of_mem_lowRank <;> assumption)
end _root_.GlobalTheory.T
