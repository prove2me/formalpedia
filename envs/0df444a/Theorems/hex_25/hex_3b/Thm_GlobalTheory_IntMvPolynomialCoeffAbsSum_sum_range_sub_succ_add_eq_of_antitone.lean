-- Prove2me | Theorems.hex_25.hex_3b.Thm_GlobalTheory_IntMvPolynomialCoeffAbsSum_sum_range_sub_succ_add_eq_of_antitone
-- name    : GlobalTheory.IntMvPolynomialCoeffAbsSum.sum_range_sub_succ_add_eq_of_antitone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:08:46.72813+00:00
-- url     : https://prove2.me/theorems/253b49e6-c946-553c-bb75-7aa9f8dbc88d
-- title:
--   Int Mv Polynomial Coeff Abs Sum: sum range sub succ add eq of antitone
-- statement:
--   The Int Mv Polynomial Coeff Abs Sum construction uses the sum range sub succ add eq of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMvPolynomialCoeffAbsSumEqSumOfSupportSubset.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMvPolynomialCoeffAbsSumEqSumOfSupportSubset.lean#L99-L107

import Mathlib
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSelfDualE
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_d4.hex_2a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_MeanMaxLeaf_LeafMMFree
import Definitions.hex_5f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntMvPolynomialCoeffAbsSumEqSumOfSupportSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.DivisionValues GlobalTheory.TestLat Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.IntMvPolynomialCoeffAbsSum
variable {σ : Type*}

theorem GlobalTheory.IntMvPolynomialCoeffAbsSum.sum_range_sub_succ_add_eq_of_antitone (e : ℕ → ℕ) (he : Antitone e) (n : ℕ) :
    ∑ i ∈ Finset.range n, (e i - e (i + 1)) + e n = e 0 := by sorry
