-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Fibrewise.SqZero.fderiv_d01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:19.529916+00:00
-- url     : https://prove2.me/submissions/70b2e755-5505-4057-a886-a563a00a2e57

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Definitions.hex_a8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseDifferentialDualBasisCancel
import Theorems.hex_ba.hex_6a.Thm_GlobalTheory_TorsionForm_Fibrewise_SqZero_hasFDerivAt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Fibrewise GlobalTheory.TorsionForm.Fibrewise.SqZero
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Fibrewise.SqZero
theorem _root_.solution (ψ : E → ℂ) (b : E) (hψ : DifferentiableAt ℝ (fderiv ℝ ψ) b) (x y : E) :
    fderiv ℝ (fun b' => d01 ψ b' x) b y = (1/2 : ℂ) * (fderiv ℝ (fderiv ℝ ψ) b y x +
      Complex.I * fderiv ℝ (fderiv ℝ ψ) b y (Complex.I • x)) := by
  have h := ((hasFDerivAt_apply ψ b hψ x).add
    ((hasFDerivAt_apply ψ b hψ (Complex.I • x)).const_mul Complex.I)).const_mul (1/2 : ℂ)
  have e : (fun b' => d01 ψ b' x) = fun b' => (1/2 : ℂ) * (fderiv ℝ ψ b' x +
      Complex.I * fderiv ℝ ψ b' (Complex.I • x)) := rfl
  have h' : fderiv ℝ (fun b' => (1/2 : ℂ) * (fderiv ℝ ψ b' x +
      Complex.I * fderiv ℝ ψ b' (Complex.I • x))) b = _ := h.fderiv
  rw [e, h']
  simp
  ring
end GlobalTheory.TorsionForm.Fibrewise.SqZero
