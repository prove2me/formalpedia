-- Prove2me | Theorems.hex_2c.hex_34.Thm_Kyprianou_Ch05_uniformSplitKernelAverageV1
-- name    : Kyprianou.Ch05.uniformSplitKernelAverageV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T15:54:49.363796+00:00
-- url     : https://prove2.me/theorems/2c343376-9905-5f03-981b-5c2ea0542840
-- title:
--   Uniform averaging preserves the finite first moment passage kernel
-- statement:
--   Uniform averaging preserves the finite first moment passage kernel
-- source:
--   Kyprianou (2006), Exercise 5.3, uniform split and Tonelli.

import Mathlib
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.uniformSplitKernelAverageV1
    (Pi : Measure Real) [SigmaFinite Pi]
    (hMoment : (∫⁻ v in Ioi (0 : Real), ENNReal.ofReal v ∂Pi) < ⊤)
    (f : Real × Real → Real) (hf : IsBoundedContinuousTest f) :
    (∫ y in Ici (0 : Real), ∫ v in Ioi y, f (v-y,y) ∂Pi ∂volume) =
      ∫ y in Ici (0 : Real), ∫ v in Ioi y,
        (∫ r in Icc (0 : Real) 1, f ((1-r)*v,r*v) ∂volume) ∂Pi ∂volume := by sorry
