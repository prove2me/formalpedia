-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.d01_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:52:49.063167+00:00
-- url     : https://prove2.me/submissions/28c33203-5160-4fad-88b1-daf9c92b4470

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {m : ℕ} {φ : V → ℂ} {F : V → Ext m} {P : V} (hφ : DifferentiableAt ℝ φ P)
    (hF : DifferentiableAt ℝ F P) (v : V) :
    d01 (fun Q => φ Q • F Q) P v = d01 φ P v • F P + φ P • d01 F P v := by
  simp only [d01, fderiv_fun_smul hφ hF, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  module
end GlobalTheory.TorsionForm.FlatAcyc
