-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Leibniz.d01_comp_fst_eq_of_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:24:41.092911+00:00
-- url     : https://prove2.me/submissions/4a01aa5a-0bb6-470b-a438-f75519ae7a20

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_TorsionForm_Leibniz_fderiv_fst_comp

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
namespace GlobalTheory.TorsionForm.Leibniz
theorem _root_.solution {ψ : E → ℂ} {P : Pt E g} (hψ : DifferentiableAt ℝ ψ P.1) (w : Pt E g) :
    d01 (fun Q : Pt E g => ψ Q.1) P w = d01 ψ P.1 w.1 := by
  simp only [d01, fderiv_fst_comp hψ, Prod.smul_fst]
end GlobalTheory.TorsionForm.Leibniz
