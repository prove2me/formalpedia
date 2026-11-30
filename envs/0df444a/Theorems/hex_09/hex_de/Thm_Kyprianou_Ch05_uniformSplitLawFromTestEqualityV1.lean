-- Prove2me | Theorems.hex_09.hex_de.Thm_Kyprianou_Ch05_uniformSplitLawFromTestEqualityV1
-- name    : Kyprianou.Ch05.uniformSplitLawFromTestEqualityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:05:13.700942+00:00
-- url     : https://prove2.me/theorems/09deb4ab-5fd2-544a-9a09-8439cff7aab1
-- title:
--   Uniform split law from bounded test equality
-- statement:
--   Uniform split law from bounded test equality
-- source:
--   Kyprianou (2006), Exercise 5.3.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitLawFromTestEqualityV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (V W Z Uunif : Omega → Real)
    (hV : Measurable V) (hW : Measurable W)
    (hZ : Measurable Z) (hU : Measurable Uunif)
    (hUniform : Measure.map Uunif P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hIndependent : ∀ (A : Set Real) (B : Set (Real × Real × Real)),
      MeasurableSet A → MeasurableSet B →
      P {w | Uunif w ∈ A ∧ (V w,W w,Z w) ∈ B} =
        P {w | Uunif w ∈ A} * P {w | (V w,W w,Z w) ∈ B})
    (hTest : ∀ f : Real × Real → Real, IsBoundedContinuousTest f →
      (∫ w, f (V w,W w) ∂P) =
        ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P) :
    Measure.map (fun w => (V w,W w)) P =
      Measure.map (fun w => ((1-Uunif w)*Z w,Uunif w*Z w)) P := by sorry
