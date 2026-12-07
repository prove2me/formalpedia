-- Prove2me | Theorems.hex_17.hex_86.Thm_GlobalTheory_T_aeval_weightedHomogeneous_chern_mem_chernCoefficientSpan
-- name    : GlobalTheory.T.aeval_weightedHomogeneous_chern_mem_chernCoefficientSpan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:57:41.283552+00:00
-- url     : https://prove2.me/theorems/17863663-08a3-5813-abef-add351c66b1a
-- title:
--   T: aeval weighted Homogeneous chern mem chern Coefficient Span
-- statement:
--   The T construction uses the aeval weighted Homogeneous chern mem chern Coefficient Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AevalWeightedHomogeneousChernMemChernCoefficientStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AevalWeightedHomogeneousChernMemChernCoefficientStatement.lean#L7-L8

import Mathlib
import Definitions.hex_e7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalWeightedHomogeneousChernMemChernCoefficient
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumSumEqSumPair
import Definitions.hex_7c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AevalWeightedHomogeneousChernMemChernCoefficientStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.GoodMetric.ChernSpan GlobalTheory.GoodMetric.PolyRep
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.aeval_weightedHomogeneous_chern_mem_chernCoefficientSpan : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (n : ℕ) (S : Type) [CommRing S] [Algebra ℝ S] (R : MvPolynomial (ι × ℕ) ℝ), R.IsWeightedHomogeneous (Prod.snd : ι × ℕ → ℕ) n → (fun A : Mat m S => aeval (fun x : ι × ℕ => (Matrix.charpolyRev (-(A x.1))).coeff x.2) R) ∈ Reach m n S := by sorry
