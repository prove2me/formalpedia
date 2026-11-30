-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.dbarV_add_dbarAdj_const_eq_fibreOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:42:17.320055+00:00
-- url     : https://prove2.me/submissions/1bf97263-0d59-4eda-aad5-4101a51dd6d6

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperator
import Theorems.hex_d7.hex_97.Thm_GlobalTheory_TorsionForm_FlatAcyc_dbar_comp_snd_vertical
import Theorems.hex_56.hex_29.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_comp_snd_vertical
import Theorems.hex_d6.hex_fd.Thm_GlobalTheory_TorsionForm_FlatAcyc_dholo_fibre_vertical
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
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
    (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (b : E) (z : Fin g → ℂ)
    (f : (Fin g → ℂ) → Ext (0 + 0 + g)) (hf : Differentiable ℝ f)
    (hh : DifferentiableAt ℝ h (b, z)) (hpos : 0 < h (b, z)),
    dbarV (fun P : Pt E g => f P.2) (b, z) + dbarAdj τ h (fun P : Pt E g => f P.2) (b, z) =
      fibreOp ((2 : ℂ) • imPart τ b) (fun z' => (Real.log (h (b, z')) : ℂ)) f z := by
  intro E _ _ g τ h b z f hf hh hpos
  have hlog : DifferentiableAt ℝ (fun Q : Pt E g => (Real.log (h Q) : ℂ)) (b, z) :=
    Complex.ofRealCLM.differentiableAt.comp (b, z) (hh.log hpos.ne')
  have e1 : ∀ a, d01 (fun P : Pt E g => f P.2) (b, z) (vert E a) = d01 f z (ev a) :=
    fun a => dbar_comp_snd_vertical (hf z) (ev a)
  have e2 : ∀ a, d10 (fun P : Pt E g => f P.2) (b, z) (vert E a) = d10 f z (ev a) :=
    fun a => dholo_comp_snd_vertical (hf z) (ev a)
  have e3 : ∀ a, d10 (fun Q : Pt E g => (Real.log (h Q) : ℂ)) (b, z) (vert E a) =
      d10 (fun z' => (Real.log (h (b, z')) : ℂ)) z (ev a) :=
    fun a => dholo_fibre_vertical hlog (ev a)
  simp only [dbarV, dbarAdj, pointDifference, fibreOp, dbarF, dbarAdjF, e1, e2, e3, Matrix.smul_apply,
    smul_eq_mul]
end GlobalTheory.TorsionForm.FlatAcyc
