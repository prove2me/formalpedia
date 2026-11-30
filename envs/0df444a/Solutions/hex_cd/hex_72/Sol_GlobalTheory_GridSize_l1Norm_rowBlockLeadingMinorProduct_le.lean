-- Prove2me | solution 1 for GlobalTheory.GridSize.l1Norm_rowBlockLeadingMinorProduct_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:56:26.754249+00:00
-- url     : https://prove2.me/submissions/2a61a42c-5868-48c4-9a05-09ff68caa302

import Mathlib
import Definitions.hex_7c.hex_a7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_PerpVecPerpSt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SumFinsuppAntidiagProdPowDivMultiFactorial
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_49.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_FormPerpVectorMemOfIntegral
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Theorems.hex_9c.hex_bb.Thm_GlobalTheory_GridSize_l1Norm_rowBlockLinearForm_le
import Theorems.hex_6b.hex_6b.Thm_GlobalTheory_GridSize_l1Norm_det_le_of_entry_bound
import Theorems.hex_27.hex_be.Thm_GlobalTheory_MvPoly_l1Norm_nonneg
import Theorems.hex_08.hex_89.Thm_GlobalTheory_MvPoly_l1Norm_prod_le
import Theorems.hex_ac.hex_85.Thm_GlobalTheory_MvPoly_l1Norm_prod_pow_le
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open scoped BigOperators
open NumberField
open GlobalTheory GlobalTheory.GridSize
open GlobalTheory.Harm GlobalTheory.MvPoly
variable {T : Type*} {p q n : ℕ}
namespace GlobalTheory.GridSize
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → Fin n → ℂ) (φ : T → Fin q → Fin n → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hε : ∀ t a, ∑ k, ‖ε t a k‖ ^ 2 ≤ R ^ 2) (hφ : ∀ t b, ∑ k, ‖φ t b k‖ ^ 2 ≤ R ^ 2)
    {N : ℕ} (hp : p ≤ N) (hq : q ≤ N) :
    l1Norm (minorProd c c' ε φ) ≤ (N * √(n : ℝ) * R) ^ typeDegree c c' := by
  have hB : 0 ≤ √(n : ℝ) * R := by positivity
  rw [minorProd, typeDegree, ← Finset.prod_pow_eq_pow_sum, mul_assoc]
  refine (l1Norm_prod_le _ _).trans (Finset.prod_le_prod (fun _ _ => l1Norm_nonneg _) fun t _ => ?_)
  rw [pow_add]
  refine (l1Norm_mul_le _ _).trans (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
  · refine (l1Norm_prod_pow_le _ _ _ (fun i => (N * (√(n : ℝ) * R)) ^ (i.val + 1))
      fun i _ => ?_).trans_eq ?_
    · exact l1Norm_det_le_of_entry_bound (by have := i.isLt; omega) _ hB
        fun a b => l1Norm_rowBlockLinearForm_le _ _ _ hR (hε _ _)
    · simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, partSize]
  · refine (l1Norm_prod_pow_le _ _ _ (fun i => (N * (√(n : ℝ) * R)) ^ (i.val + 1))
      fun i _ => ?_).trans_eq ?_
    · exact l1Norm_det_le_of_entry_bound (by have := i.isLt; omega) _ hB
        fun a b => l1Norm_rowBlockLinearForm_le _ _ _ hR (hφ _ _)
    · simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, partSize]
end GlobalTheory.GridSize
