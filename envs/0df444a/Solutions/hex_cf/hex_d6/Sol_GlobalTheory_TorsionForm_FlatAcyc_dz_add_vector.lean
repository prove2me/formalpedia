-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dz_add_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:30.778544+00:00
-- url     : https://prove2.me/submissions/bb1cee0a-fdb5-4a64-80a1-6ee8fa2d1a4b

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
theorem _root_.solution {m : ℕ} {F G : V → Ext m} {P : V} (hF : DifferentiableAt ℝ F P)
    (hG : DifferentiableAt ℝ G P) (v : V) :
    d10 (fun Q => F Q + G Q) P v = d10 F P v + d10 G P v := by
  simp only [d10, fderiv_fun_add hF hG, ContinuousLinearMap.add_apply]
  module
end GlobalTheory.TorsionForm.FlatAcyc
