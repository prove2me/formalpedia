-- Prove2me | solution 1 for Kyprianou.Ch05.uniformSplitTriangleFubiniV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:04:11.819809+00:00
-- url     : https://prove2.me/submissions/255ebbd2-c73d-4b64-b11b-8f4693c8fd0b

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
import Theorems.hex_f1.hex_5a.Thm_Kyprianou_Ch05_uniformSplitTriangleMassV1
import Theorems.hex_77.hex_78.Thm_Kyprianou_Ch05_uniformSplitTriangleFubiniFiniteV1
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
/-- The first moment bounds triangle mass; apply the finite triangle identity. -/
theorem solution
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ v, ∫ y in Ico (0 : Real) v, f (v-y,y) ∂volume ∂Pi := by
  exact uniformSplitTriangleFubiniFiniteV1 Pi (uniformSplitTriangleMassV1 Pi hMoment) f hf
