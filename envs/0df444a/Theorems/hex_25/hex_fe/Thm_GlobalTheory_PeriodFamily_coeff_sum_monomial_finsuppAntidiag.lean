-- Prove2me | Theorems.hex_25.hex_fe.Thm_GlobalTheory_PeriodFamily_coeff_sum_monomial_finsuppAntidiag
-- name    : GlobalTheory.PeriodFamily.coeff_sum_monomial_finsuppAntidiag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:48:14.839561+00:00
-- url     : https://prove2.me/theorems/25fe3314-99dc-57f4-9501-d482d04a699d
-- title:
--   Period Family: coeff sum monomial finsupp Antidiag
-- statement:
--   The Period Family construction uses the coeff sum monomial finsupp Antidiag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPolynomialEvalAlgebraMulOfProdEqZero.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorPolynomialEvalAlgebraMulOfProdEqZero.lean#L50-L57

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_da.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWordEqCoeff
import Definitions.hex_1e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraMulOfProdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.PeriodFamily
variable {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D]
variable [Algebra ℂ D]
omit [Algebra ℂ D] [CommRing D]

theorem GlobalTheory.PeriodFamily.coeff_sum_monomial_finsuppAntidiag (N : ℕ) (F : MvPowerSeries I ℂ) (n : I →₀ ℕ)
    (hn : n.degree < N + 1) :
    MvPolynomial.coeff n (∑ k ∈ Finset.range (N + 1),
      ∑ m ∈ Finset.finsuppAntidiag (Finset.univ : Finset I) k,
        MvPolynomial.monomial m (MvPowerSeries.coeff m F)) = MvPowerSeries.coeff n F := by sorry
