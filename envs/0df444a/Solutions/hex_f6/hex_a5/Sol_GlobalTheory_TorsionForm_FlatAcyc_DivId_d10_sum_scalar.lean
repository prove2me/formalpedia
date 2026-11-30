-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DivId.d10_sum_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:27:08.067512+00:00
-- url     : https://prove2.me/submissions/d9063530-b18a-48a7-9038-7e4f147ff389

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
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
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId
namespace GlobalTheory.TorsionForm.FlatAcyc.DivId
theorem _root_.solution {g : ℕ} {ι : Type} (s : Finset ι) {F : ι → (Fin g → ℂ) → ℂ}
    {P : Fin g → ℂ} (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) P) (v : Fin g → ℂ) :
    d10 (fun Q => ∑ i ∈ s, F i Q) P v = ∑ i ∈ s, d10 (F i) P v := by
  simp only [d10, fderiv_fun_sum hF, ContinuousLinearMap.sum_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
end GlobalTheory.TorsionForm.FlatAcyc.DivId
