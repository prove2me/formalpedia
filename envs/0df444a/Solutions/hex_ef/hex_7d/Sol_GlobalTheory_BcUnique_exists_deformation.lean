-- Prove2me | solution 1 for GlobalTheory.BcUnique.exists_deformation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:33:49.141933+00:00
-- url     : https://prove2.me/submissions/e0a377d2-6cbf-4b68-b656-26ce2e27f672

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_a4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormLeOpNormBlockDiagonal
import Definitions.hex_34.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationToSplit
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_BcUnique_Deform_isSplit_graded
import Theorems.hex_15.hex_08.Thm_GlobalTheory_BcUnique_Deform_isInduced_family
import Theorems.hex_1a.hex_6d.Thm_GlobalTheory_BcUnique_Deform_isPull_infty
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_BcUnique_Deform_isPull_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.AnForm.M (crd0 crd1 projectiveLineChartAtZero projectiveLineChartAtInfinity)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open scoped ContDiff ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.BcUnique
namespace GlobalTheory.BcUnique
theorem _root_.solution {M : Type} [TopologicalSpace M] {n r s : ℕ} (A : HolAtlas M n) (T : HermSeq A r s)
    (h : IsInduced T) : ∃ (T' : HermSeq (famAtlas A) r s) (T₀ : HermSeq A r s), T₀.IsSplit ∧
      T.IsPull T' (fib OnePoint.infty) ∧ T₀.IsPull T' (fib ((0 : ℂ) : OnePoint ℂ)) ∧ IsInduced T' :=
  ⟨Deform.family T, Deform.graded T, Deform.isSplit_graded T, Deform.isPull_infty T, Deform.isPull_zero h,
    Deform.isInduced_family h⟩
end GlobalTheory.BcUnique
