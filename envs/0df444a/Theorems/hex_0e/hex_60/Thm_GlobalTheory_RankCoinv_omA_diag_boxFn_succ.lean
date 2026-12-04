-- Prove2me | Theorems.hex_0e.hex_60.Thm_GlobalTheory_RankCoinv_omA_diag_boxFn_succ
-- name    : GlobalTheory.RankCoinv.omA_diag_boxFn_succ
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:19:50.752894+00:00
-- url     : https://prove2.me/theorems/0e606ded-05e3-5a53-bd31-00bd18970523
-- title:
--   Rank Coinv: om A diag box Fn succ
-- statement:
--   The Rank Coinv construction uses the om A diag box Fn succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFunctionDiagonalAction.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxFunctionDiagonalAction.lean#L10-L38

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_ac.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFunctionDiagonalAction
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.RankCoinv

theorem GlobalTheory.RankCoinv.omA_diag_boxFn_succ :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] (ϖ : kˣ) (ν β : kˣ →* ℂˣ) (i₀ : A) (C : Matrix A D k), (∀ j, C i₀ j = 0) → ∀ m n : ℕ, GlobalTheory.SplitFlip.omA ν β (GlobalTheory.SplitFlip.diagGL (Function.update 1 i₀ ϖ)) 1 (GlobalTheory.RankCoinv.boxFn ϖ C (Function.update (fun _ => m) i₀ n)) = ((((ν ϖ)⁻¹ : ℂˣ) : ℂ) * GlobalTheory.SplitFlip.apow ϖ (-(Fintype.card D : ℂ) / 2)) • GlobalTheory.RankCoinv.boxFn ϖ C (Function.update (fun _ => m) i₀ (n + 1)) := by sorry
