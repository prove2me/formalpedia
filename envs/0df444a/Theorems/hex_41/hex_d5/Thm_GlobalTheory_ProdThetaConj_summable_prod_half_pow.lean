-- Prove2me | Theorems.hex_41.hex_d5.Thm_GlobalTheory_ProdThetaConj_summable_prod_half_pow
-- name    : GlobalTheory.ProdThetaConj.summable_prod_half_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:18:26.628166+00:00
-- url     : https://prove2.me/theorems/41d5e8fe-3956-44d8-b408-c3bfbfb31450
-- title:
--   Prod Theta Conj: summable prod half pow
-- statement:
--   The Prod Theta Conj construction uses the summable prod half pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LineDerivListCompForm.lean#L43-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LineDerivListCompForm.lean#L43-L58

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_23.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeries
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
import Definitions.hex_58.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LineDerivListCompForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.ProdThetaConj
variable {σ : Type*} [Fintype σ] [DecidableEq σ]
omit [DecidableEq σ]

theorem GlobalTheory.ProdThetaConj.summable_prod_half_pow : Summable fun α : σ →₀ ℕ => ∏ j, (1 / 2 : ℝ) ^ α j := by sorry
