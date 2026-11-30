-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.dbarAdjF_dbarAdjF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:03:40.842861+00:00
-- url     : https://prove2.me/submissions/7e42d75c-aebf-414f-a109-250e3925642c

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_2d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10ProductRuleSymmetric
import Theorems.hex_4a.hex_cd.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_contrL_apply
import Theorems.hex_ed.hex_3f.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_adjL_comm
import Theorems.hex_a7.hex_ce.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_d10_comp_linearMap
import Theorems.hex_f8.hex_df.Thm_GlobalTheory_TorsionForm_FlatAcyc_DbarAdjSq_dbarAdjF_eq
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_73.hex_cc.Thm_GlobalTheory_TorsionForm_FlatAcyc_d10_smul
import Theorems.hex_cf.hex_d6.Thm_GlobalTheory_TorsionForm_FlatAcyc_dz_add_vector
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_52.hex_53.Thm_P2M_GlobalTheory_TorsionForm_FlatAcyc_d10_finset_sum__cf068de4f336
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply


attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq.contrL_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
namespace GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
theorem _root_.solution : ∀ {g : ℕ} (G : Matrix (Fin g) (Fin g) ℂ) (ψ : (Fin g → ℂ) → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f) (hψ : Differentiable ℝ ψ)
    (hf1 : ∀ v, Differentiable ℝ (fun z => d10 f z v)) (hψ1 : ∀ v, Differentiable ℝ (fun z => d10 ψ z v))
    (hsf : ∀ z v w, d10 (fun z' => d10 f z' v) z w = d10 (fun z' => d10 f z' w) z v)
    (hsψ : ∀ z v w, d10 (fun z' => d10 ψ z' v) z w = d10 (fun z' => d10 ψ z' w) z v)
    (z : Fin g → ℂ), dbarAdjF G ψ (dbarAdjF G ψ f) z = 0 := by
  intro g G ψ f hf hψ hf1 hψ1 hsf hsψ z
  set A : Fin g → (Fin g → ℂ) → Ext (0 + 0 + g) := fun a z => d10 f z (ev a) + d10 ψ z (ev a) • f z
    with hAdef
  have hA : ∀ a, Differentiable ℝ (A a) := fun a => (hf1 _).add ((hψ1 _).smul hf)
  have hE : dbarAdjF G ψ f = fun z => ∑ a', adjL G a' (A a' z) := funext (dbarAdjF_eq G ψ f)
  have hd : ∀ a, d10 (dbarAdjF G ψ f) z (ev a) = ∑ a', adjL G a' (d10 (A a') z (ev a)) := by
    intro a
    rw [hE, d10_finset_sum']
    · exact Finset.sum_congr rfl fun a' _ => d10_comp_linearMap _ ((hA a') z) _
    · intro a' _
      exact ((adjL G a').restrictScalars ℝ).toContinuousLinearMap.differentiableAt.comp z ((hA a') z)
  have hdA : ∀ a a', d10 (A a') z (ev a) = d10 (fun z' => d10 f z' (ev a')) z (ev a) +
      (d10 (fun z' => d10 ψ z' (ev a')) z (ev a) • f z + d10 ψ z (ev a') • d10 f z (ev a)) := by
    intro a a'
    show d10 (fun z' => d10 f z' (ev a') + d10 ψ z' (ev a') • f z') z (ev a) = _
    rw [dz_add_vector (G := fun z' => d10 ψ z' (ev a') • f z') ((hf1 _) z) (((hψ1 _) z).smul (hf z)),
      d10_smul ((hψ1 _) z) (hf z)]
  set B : Fin g → Fin g → Ext (0 + 0 + g) := fun a a' =>
    d10 (fun z' => d10 f z' (ev a')) z (ev a) +
      (d10 (fun z' => d10 ψ z' (ev a')) z (ev a) • f z + d10 ψ z (ev a') • d10 f z (ev a)) +
      d10 ψ z (ev a) • A a' z with hBdef
  have hB : ∀ a a', B a a' = B a' a := by
    intro a a'
    simp only [hBdef, hAdef]
    rw [hsf z (ev a') (ev a), hsψ z (ev a') (ev a)]
    simp only [smul_add, smul_smul]
    rw [mul_comm (d10 ψ z (ev a)) (d10 ψ z (ev a'))]
    abel
  have hX : dbarAdjF G ψ (dbarAdjF G ψ f) z = ∑ a, ∑ a', adjL G a (adjL G a' (B a a')) := by
    rw [dbarAdjF_eq G ψ (dbarAdjF G ψ f) z]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hd a, dbarAdjF_eq G ψ f z, Finset.smul_sum, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [← map_smul, ← map_add, hdA]
  have hneg : dbarAdjF G ψ (dbarAdjF G ψ f) z = -dbarAdjF G ψ (dbarAdjF G ψ f) z := by
    conv_rhs => rw [hX, Finset.sum_comm, ← Finset.sum_neg_distrib]
    rw [hX]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [adjL_comm, hB]
  funext S
  have h' := congrFun hneg S
  simp only [Pi.neg_apply] at h'
  show dbarAdjF G ψ (dbarAdjF G ψ f) z S = 0
  linear_combination h' / 2
end GlobalTheory.TorsionForm.FlatAcyc.DbarAdjSq
