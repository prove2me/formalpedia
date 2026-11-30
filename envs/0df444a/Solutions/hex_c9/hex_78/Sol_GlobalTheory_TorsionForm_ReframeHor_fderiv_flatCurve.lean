-- Prove2me | solution 1 for GlobalTheory.TorsionForm.ReframeHor.fderiv_flatCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:14.756443+00:00
-- url     : https://prove2.me/submissions/249b0de8-7137-4010-bbad-bcc98139e714

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_cb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontal
import Theorems.hex_c9.hex_ad.Thm_GlobalTheory_TorsionForm_ReframeHor_differentiableAt_per

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ReframeHor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.ReframeHor
theorem _root_.solution (σ : E → Matrix (Fin g) (Fin g) ℂ) {b₀ : E}
    (hσ : ∀ i j, DifferentiableAt ℂ (fun b => σ b i j) b₀) (x : Fl g) (v : E) :
    fderiv ℝ (fun b => ((b, per (σ b) x) : Pt E g)) b₀ v =
      (v, fderiv ℂ (fun b => per (σ b) x) b₀ v) := by
  have hd := (differentiableAt_per σ hσ x).hasFDerivAt.restrictScalars ℝ
  have h : HasFDerivAt (fun b => ((b, per (σ b) x) : Pt E g))
      ((ContinuousLinearMap.id ℝ E).prod
        ((fderiv ℂ (fun b => per (σ b) x) b₀).restrictScalars ℝ)) b₀ :=
    (hasFDerivAt_id (𝕜 := ℝ) b₀).prodMk hd
  rw [h.fderiv]
  rfl
end GlobalTheory.TorsionForm.ReframeHor
