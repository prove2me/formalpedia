-- Prove2me | Theorems.hex_01.hex_5c.Thm_Kyprianou_Ch05_uniformSplitIndependentIntegralV1
-- name    : Kyprianou.Ch05.uniformSplitIndependentIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:54:51.77153+00:00
-- url     : https://prove2.me/theorems/015c66af-ff2c-4954-b529-77a84e56c375
-- title:
--   Independent uniform split expectation is iterated integration
-- statement:
--   Independent uniform split expectation is iterated integration
-- source:
--   Kyprianou (2006), Exercise 5.3, uniform split and Tonelli.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitIndependentIntegralV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U Z : Omega → Real) (hU : Measurable U) (hZ : Measurable Z)
    (hUniform : Measure.map U P = (volume : Measure Real).restrict (Icc (0 : Real) 1))
    (hInd : ∀ A B : Set Real, MeasurableSet A → MeasurableSet B →
      P {w | U w ∈ A ∧ Z w ∈ B} = P {w | U w ∈ A} * P {w | Z w ∈ B})
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ w, f ((1-U w)*Z w,U w*Z w) ∂P) =
      ∫ w, (∫ r in Icc (0 : Real) 1, f ((1-r)*Z w,r*Z w) ∂volume) ∂P := by sorry
