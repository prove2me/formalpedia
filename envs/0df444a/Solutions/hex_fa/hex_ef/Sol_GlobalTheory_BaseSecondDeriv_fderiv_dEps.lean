-- Prove2me | solution 1 for GlobalTheory.BaseSecondDeriv.fderiv_dEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:19:28.846544+00:00
-- url     : https://prove2.me/submissions/ed7de265-121e-4816-916c-0e041a217e3d

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.BaseSecondDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.BaseSecondDeriv
theorem _root_.solution (ε : ℂ) {φ : E → ℂ} {b : E} (hφ : ContDiffAt ℝ 2 φ b) (v u : E) :
    fderiv ℝ (fun b' => dEps ε φ b' v) b u =
      (1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ φ) b u v + ε * fderiv ℝ (fderiv ℝ φ) b u (Complex.I • v)) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) b :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h2 : ∀ x : E, HasFDerivAt (fun b' => fderiv ℝ φ b' x)
      ((ContinuousLinearMap.apply ℝ ℂ x).comp (fderiv ℝ (fderiv ℝ φ) b)) b := fun x =>
    (ContinuousLinearMap.apply ℝ ℂ x).hasFDerivAt.comp b h1.hasFDerivAt
  have h3 := (((h2 v).fun_add ((h2 (Complex.I • v)).const_mul ε)).const_mul (1 / 2 : ℂ)).fderiv
  unfold dEps
  rw [h3]
  simp [mul_add]
end GlobalTheory.BaseSecondDeriv
