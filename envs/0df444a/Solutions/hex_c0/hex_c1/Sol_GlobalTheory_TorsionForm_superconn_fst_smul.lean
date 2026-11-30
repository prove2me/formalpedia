-- Prove2me | solution 1 for GlobalTheory.TorsionForm.superconn_fst_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:41:07.914389+00:00
-- url     : https://prove2.me/submissions/c0ce8d62-a4c4-4fe6-9d4c-0ccfbeb717ee

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnBaseSmulLeibniz
import Theorems.hex_62.hex_8a.Thm_GlobalTheory_TorsionForm_Leibniz_d10_smul_base_leibniz_of_differentiableAt
import Theorems.hex_75.hex_9f.Thm_GlobalTheory_TorsionForm_Leibniz_d01_smul_base_leibniz_of_differentiableAt
import Theorems.hex_54.hex_9e.Thm_GlobalTheory_TorsionForm_Leibniz_d10_apply_zero_direction
import Theorems.hex_a7.hex_39.Thm_GlobalTheory_TorsionForm_Leibniz_d01_apply_zero_direction
import Theorems.hex_49.hex_86.Thm_GlobalTheory_TorsionForm_connForm_smul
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
open GlobalTheory.TorsionForm.Leibniz
namespace GlobalTheory.TorsionForm
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) {φ : E → ℂ}
    {σ : Pt E g → Ext (n + n + g)} {P : Pt E g}, DifferentiableAt ℝ φ P.1 → DifferentiableAt ℝ σ P →
    superconn τ h β u (fun Q => φ Q.1 • σ Q) P = φ P.1 • superconn τ h β u σ P + baseD β φ P.1 (σ P) := by
  intro E _ _ g n τ h β u φ σ P hφ hσ
  have hn : ∀ v, pointDifference (n := n) h (fun Q => φ Q.1 • σ Q) P v =
      φ P.1 • pointDifference h σ P v + d10 φ P.1 v.1 • σ P := by
    intro v
    unfold pointDifference
    rw [d10_smul_base_leibniz_of_differentiableAt hφ hσ, smul_add, smul_comm (d10 _ P v) (φ P.1) (σ P)]
    abel
  have e1 : nablaE τ h β (fun Q => φ Q.1 • σ Q) P = φ P.1 • nablaE τ h β σ P + baseD β φ P.1 (σ P) := by
    simp only [nablaE, baseD, hn, d01_smul_base_leibniz_of_differentiableAt hφ hσ, connForm_smul, wedge_add, wedge_smul,
      Finset.smul_sum, smul_add, ← Finset.sum_add_distrib, hor]
    refine Finset.sum_congr rfl fun i _ => ?_
    abel
  have e2 : dbarV (fun Q => φ Q.1 • σ Q) P = φ P.1 • dbarV σ P := by
    simp only [dbarV, d01_smul_base_leibniz_of_differentiableAt hφ hσ, vert, d01_apply_zero_direction, zero_smul, add_zero, wedge_smul,
      Finset.smul_sum]
  have e3 : dbarAdj τ h (fun Q => φ Q.1 • σ Q) P = φ P.1 • dbarAdj τ h σ P := by
    simp only [dbarAdj, hn, vert, d10_apply_zero_direction, zero_smul, add_zero, contr_smul, Finset.smul_sum,
      smul_neg, smul_comm (φ P.1)]
  simp only [superconn, e1, e2, e3, smul_add, smul_comm (φ P.1) (Real.sqrt u : ℂ)]
  abel
end GlobalTheory.TorsionForm
