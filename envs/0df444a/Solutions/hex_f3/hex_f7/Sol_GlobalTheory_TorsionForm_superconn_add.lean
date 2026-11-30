-- Prove2me | solution 1 for GlobalTheory.TorsionForm.superconn_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:43:27.626844+00:00
-- url     : https://prove2.me/submissions/a29e00cc-cec4-4546-a3c9-1f9c88d0524d

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_24.hex_1b.Thm_GlobalTheory_TorsionForm_connForm_add
import Theorems.hex_e8.hex_fa.Thm_GlobalTheory_TorsionForm_dbar_add_vector
import Theorems.hex_70.hex_08.Thm_GlobalTheory_TorsionForm_holomorphicConnection_add_section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {s₁ s₂ : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ)
    (h₁ : DifferentiableAt ℝ s₁ P) (h₂ : DifferentiableAt ℝ s₂ P) :
    superconn τ h β u (fun Q => s₁ Q + s₂ Q) P = superconn τ h β u s₁ P + superconn τ h β u s₂ P := by
  have e1 : nablaE τ h β (fun Q => s₁ Q + s₂ Q) P = nablaE τ h β s₁ P + nablaE τ h β s₂ P := by
    simp only [nablaE, holomorphicConnection_add_section h h₁ h₂, dbar_add_vector h₁ h₂, connForm_add, wedge_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    abel
  have e2 : dbarV (fun Q => s₁ Q + s₂ Q) P = dbarV s₁ P + dbarV s₂ P := by
    simp only [dbarV, dbar_add_vector h₁ h₂, wedge_add, ← Finset.sum_add_distrib]
  have e3 : dbarAdj τ h (fun Q => s₁ Q + s₂ Q) P = dbarAdj τ h s₁ P + dbarAdj τ h s₂ P := by
    simp only [dbarAdj, holomorphicConnection_add_section h h₁ h₂, contr_add, smul_add, Finset.sum_add_distrib, neg_add]
  simp only [superconn, e1, e2, e3, smul_add]
  abel
end GlobalTheory.TorsionForm
