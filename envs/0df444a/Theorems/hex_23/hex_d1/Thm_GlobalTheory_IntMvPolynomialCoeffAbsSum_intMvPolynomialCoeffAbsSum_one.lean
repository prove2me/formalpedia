-- Prove2me | Theorems.hex_23.hex_d1.Thm_GlobalTheory_IntMvPolynomialCoeffAbsSum_intMvPolynomialCoeffAbsSum_one
-- name    : GlobalTheory.IntMvPolynomialCoeffAbsSum.intMvPolynomialCoeffAbsSum_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:35:50.601217+00:00
-- url     : https://prove2.me/theorems/23d1e26c-d334-575b-b740-d8a67d5c9612
-- title:
--   Int Mv Polynomial Coeff Abs Sum: int Mv Polynomial Coeff Abs Sum one
-- statement:
--   The Int Mv Polynomial Coeff Abs Sum construction uses the int Mv Polynomial Coeff Abs Sum one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMvPolynomialCoeffAbsSumEqSumOfSupportSubset.lean#L65-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntMvPolynomialCoeffAbsSumEqSumOfSupportSubset.lean#L65-L65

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

theorem GlobalTheory.IntMvPolynomialCoeffAbsSum.intMvPolynomialCoeffAbsSum_one : l1 (1 : MvPolynomial σ ℤ) = 1 := by sorry
