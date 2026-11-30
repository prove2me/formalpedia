-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dbarF_dbarF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:29.573443+00:00
-- url     : https://prove2.me/submissions/23735013-c93d-4292-88b0-0ccded681a73

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_81.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSquaredEqZero
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_6f.hex_55.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_sum
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_wedge_comm
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_6b.hex_cb.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedge_wedge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {g : ℕ} (f : (Fin g → ℂ) → Ext (0 + 0 + g))
    (hf1 : ∀ v, Differentiable ℝ (fun z => d01 f z v))
    (hsym : ∀ z v w, d01 (fun z' => d01 f z' v) z w = d01 (fun z' => d01 f z' w) z v)
    (z : Fin g → ℂ) : dbarF (dbarF f) z = 0 := by
  set A : Fin g → Fin g → Ext (0 + 0 + g) :=
    fun d a => d01 (fun z' => d01 f z' (ev a)) z (ev d) with hA
  have hdiff : ∀ a, DifferentiableAt ℝ (fun z' => wedge (dzb 0 a) (d01 f z' (ev a))) z := fun a =>
    ((wedgeR (dzb 0 a)).differentiable.comp (hf1 (ev a))).differentiableAt
  have h1 : ∀ d, d01 (fun z' => ∑ a, wedge (dzb 0 a) (d01 f z' (ev a))) z (ev d) =
      ∑ a, wedge (dzb 0 a) (A d a) := by
    intro d
    rw [d01_sum Finset.univ (fun a _ => hdiff a)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    exact dbar_wedge_comm (dzb 0 a) ((hf1 (ev a)) z) (ev d)
  have hX : dbarF (dbarF f) z = ∑ d, ∑ a, wedge (dzb 0 d) (wedge (dzb 0 a) (A d a)) := by
    unfold dbarF
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [h1 d]
    have := map_sum (wedgeR (dzb 0 d)) (fun a => wedge (dzb 0 a) (A d a)) Finset.univ
    simpa only [wedgeR_apply] using this
  have hneg : ∑ d, ∑ a, wedge (dzb 0 d) (wedge (dzb 0 a) (A d a)) =
      -∑ d, ∑ a, wedge (dzb 0 d) (wedge (dzb 0 a) (A d a)) := by
    conv_lhs =>
      arg 2; ext d; arg 2; ext a
      rw [wedge_wedge, show A d a = A a d from hsym z (ev a) (ev d)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  rw [hX]
  exact self_eq_neg.mp hneg
end GlobalTheory.TorsionForm.FlatAcyc
