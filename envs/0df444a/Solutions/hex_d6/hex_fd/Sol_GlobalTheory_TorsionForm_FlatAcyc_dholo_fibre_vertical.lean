-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dholo_fibre_vertical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:52.83635+00:00
-- url     : https://prove2.me/submissions/d9c087e2-4555-498f-ae4a-d6a7294cd127

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
import Theorems.hex_63.hex_fd.Thm_GlobalTheory_TorsionForm_FlatAcyc_fderiv_fibre_apply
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
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution {φ : Pt E g → W} {b : E} {z : Fin g → ℂ}
    (hφ : DifferentiableAt ℝ φ (b, z)) (v : Fin g → ℂ) :
    d10 φ (b, z) ((0 : E), v) = d10 (fun z' => φ (b, z')) z v := by
  simp only [d10, fderiv_fibre_apply hφ, Prod.smul_mk, smul_zero]
end GlobalTheory.TorsionForm.FlatAcyc
