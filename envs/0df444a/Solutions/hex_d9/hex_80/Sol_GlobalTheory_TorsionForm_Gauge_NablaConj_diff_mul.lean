-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.diff_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:56:59.123024+00:00
-- url     : https://prove2.me/submissions/4a493742-97d7-4a06-ac9e-3e84b6ceb1cf

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat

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
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor GlobalTheory.TorsionForm.FrameContr
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution {ι κ μ : Type} [Fintype κ] (f : V → Matrix ι κ ℂ) (f' : V → Matrix κ μ ℂ) (b : V)
    (hf : ∀ i k, DifferentiableAt ℝ (fun b' => f b' i k) b)
    (hf' : ∀ i k, DifferentiableAt ℝ (fun b' => f' b' i k) b) (i : ι) (j : μ) :
    DifferentiableAt ℝ (fun b' => (f b' * f' b') i j) b := by
  simp only [Matrix.mul_apply]
  exact DifferentiableAt.fun_sum fun k _ => (hf i k).mul (hf' k j)
end GlobalTheory.TorsionForm.Gauge.NablaConj
