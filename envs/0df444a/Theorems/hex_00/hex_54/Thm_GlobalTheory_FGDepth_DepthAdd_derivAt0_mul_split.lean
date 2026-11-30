-- Prove2me | Theorems.hex_00.hex_54.Thm_GlobalTheory_FGDepth_DepthAdd_derivAt0_mul_split
-- name    : GlobalTheory.FGDepth.DepthAdd.derivAt0_mul_split
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:11:26.528056+00:00
-- url     : https://prove2.me/theorems/0054c05b-be85-5c77-977b-e4f3800a2293
-- title:
--   Depth Add: deriv At0 mul split
-- statement:
--   The Depth Add construction uses the deriv At0 mul split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L179-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalGroupOperatorDepthMulDisjointColumns.lean#L179-L198

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}

theorem GlobalTheory.FGDepth.DepthAdd.derivAt0_mul_split {T : Set σ} (P Q : MvPolynomial σ C) (A B : MvPowerSeries σ C)
    (hP : ∀ α ∈ P.support, ∀ y ∈ α.support, y ∈ T)
    (hQ : ∀ α ∈ Q.support, ∀ y ∈ α.support, y ∉ T)
    (hA : SuppIn T A) (hB : SuppIn Tᶜ B) :
    derivAt0 (P * Q) (A * B) = derivAt0 P A * derivAt0 Q B := by sorry
