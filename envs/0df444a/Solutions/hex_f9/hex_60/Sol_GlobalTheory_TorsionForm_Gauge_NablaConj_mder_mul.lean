-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.mder_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:58:32.861857+00:00
-- url     : https://prove2.me/submissions/4bda073e-7969-4c91-aeac-78c62be3961b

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
theorem _root_.solution {ι κ μ : Type} [Fintype κ] (f : V → Matrix ι κ ℂ) (f' : V → Matrix κ μ ℂ) (b v : V)
    (hf : ∀ i k, DifferentiableAt ℝ (fun b' => f b' i k) b)
    (hf' : ∀ i k, DifferentiableAt ℝ (fun b' => f' b' i k) b) :
    mder (fun b' => f b' * f' b') b v = mder f b v * f' b + f b * mder f' b v := by
  ext i j
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hf i k).hasFDerivAt.mul (hf' k j).hasFDerivAt
  simp only [mder, Matrix.mul_apply, Matrix.of_apply, Matrix.add_apply]
  erw [h.fderiv]
  simp [ContinuousLinearMap.sum_apply, Finset.sum_add_distrib, add_comm, mul_comm]
end GlobalTheory.TorsionForm.Gauge.NablaConj
