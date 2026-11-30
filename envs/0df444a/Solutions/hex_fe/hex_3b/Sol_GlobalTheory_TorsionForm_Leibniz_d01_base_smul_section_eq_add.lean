-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d01_base_smul_section_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:45:51.025363+00:00
-- url     : https://prove2.me/submissions/7902948f-6c4e-47aa-83ff-28708ba627d1

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_12.hex_43.Thm_GlobalTheory_TorsionForm_Leibniz_d01_smul_eq_add_of_differentiableAt
import Theorems.hex_ef.hex_f3.Thm_GlobalTheory_TorsionForm_Leibniz_d01_comp_fst_eq_of_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
  {ψ : E → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution (hψ : DifferentiableAt ℝ ψ P.1) (hr : DifferentiableAt ℝ r P) (w : Pt E g) :
    d01 (fun Q => ψ Q.1 • r Q) P w = ψ P.1 • d01 r P w + d01 ψ P.1 w.1 • r P := by
  have hc : DifferentiableAt ℝ (fun Q : Pt E g => ψ Q.1) P := hψ.comp P differentiableAt_fst
  rw [d01_smul_eq_add_of_differentiableAt hc hr, d01_comp_fst_eq_of_differentiableAt hψ]
end GlobalTheory.TorsionForm.Leibniz
