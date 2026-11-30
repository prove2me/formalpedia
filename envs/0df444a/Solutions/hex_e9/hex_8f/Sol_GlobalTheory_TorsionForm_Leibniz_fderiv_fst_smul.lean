-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.fderiv_fst_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:00:08.482596+00:00
-- url     : https://prove2.me/submissions/ac7d666a-9862-47a3-87e2-7d0ecde39f04

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g m : ℕ}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution {φ : E → ℂ} {σ : Pt E g → Ext m} {P : Pt E g}
    (hφ : DifferentiableAt ℝ φ P.1) (hσ : DifferentiableAt ℝ σ P) (w : Pt E g) :
    fderiv ℝ (fun Q : Pt E g => φ Q.1 • σ Q) P w =
      φ P.1 • fderiv ℝ σ P w + fderiv ℝ φ P.1 w.1 • σ P := by
  have h1 : HasFDerivAt (fun Q : Pt E g => φ Q.1)
      ((fderiv ℝ φ P.1).comp (ContinuousLinearMap.fst ℝ E (Fin g → ℂ))) P :=
    hφ.hasFDerivAt.comp P hasFDerivAt_fst
  have h2 : HasFDerivAt (fun Q : Pt E g => φ Q.1 • σ Q) _ P := h1.smul hσ.hasFDerivAt
  rw [h2.fderiv]
  simp
end GlobalTheory.TorsionForm.Leibniz
