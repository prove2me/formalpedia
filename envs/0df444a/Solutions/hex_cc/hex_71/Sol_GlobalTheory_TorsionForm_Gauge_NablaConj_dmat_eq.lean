-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.dmat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:56:30.280987+00:00
-- url     : https://prove2.me/submissions/2106fbf6-80ed-4b16-a5fd-cbf5cbe4e923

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
open GlobalTheory.ExtFunctor
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution {ι κ : Type} (f : E → Matrix ι κ ℂ) (b v : E) :
    (Matrix.of fun a e => d01 (fun b' => f b' a e) b v) =
      (1 / 2 : ℂ) • (mder f b v + Complex.I • mder f b (Complex.I • v)) := by
  ext a e
  simp [d01, mder, smul_eq_mul]
end GlobalTheory.TorsionForm.Gauge.NablaConj
