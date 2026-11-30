-- Prove2me | Theorems.hex_16.hex_8b.Thm_GlobalTheory_Shares_Contain_ofWt_pow_mul
-- name    : GlobalTheory.Shares.Contain.ofWt_pow_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:37:26.213005+00:00
-- url     : https://prove2.me/theorems/168ba712-5fdf-5872-b2d7-8074fbb427d4
-- title:
--   Contain: of Wt pow mul
-- statement:
--   The Contain construction uses the of Wt pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InContainMROfAnFacts.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/InContainMROfAnFacts.lean#L35-L43

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_3c.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DescentStatementPf
import Definitions.hex_6a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GenericSectionsPolynomialDictionaryStatement
import Definitions.hex_58.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InBasisIffPointValuesLinearIndependentSpanStatement
import Definitions.hex_5a.hex_18.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IndepSpanRankTransferLargeFieldComplexStatement
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_InContainMROfAnFacts
import Theorems.hex_e4.hex_9a.Thm_GlobalTheory_Shares_BasisVals_ofWt_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Contain
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps GlobalTheory.Shares
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {N : ℕ} {wL : WeightFamilies.Wt D j} {w : Fin N → B.Cusp j wL}

theorem GlobalTheory.Shares.Contain.ofWt_pow_mul (hs : ∀ i, OfWt X wL (secP X w i))
    (hm : ∀ u u' (p q : MvPolynomial (Idx D j N) X.Forms), OfWt X u p → OfWt X u' q → OfWt X (wadd u u') (p * q))
    (i : Fin (WeightFamilies.dimY D j + 1)) (u : WeightFamilies.Wt D j) (n m : ℕ) {p : MvPolynomial (Idx D j N) X.Forms}
    (hp : OfWt X (addL u wL n) p) : OfWt X (addL u wL (n + m)) (secP X w i ^ m * p) := by sorry
