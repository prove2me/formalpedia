-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalAddFactorV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:53:24.464519+00:00
-- url     : https://prove2.me/submissions/1bac1aa5-ea0c-46ef-9155-8a3d7ac1afcc

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_a9.hex_35.Thm_Kyprianou_Ch06_Bridges_survivalMulFactorV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (life : Omega → WithTop NNReal) (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} = ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (s t : NNReal) :
    P {w | ((s + t : NNReal) : WithTop NNReal) < life w} = P {w | (s : WithTop NNReal) < life w} * ENNReal.ofReal (Real.exp (-q * (t : Real))) := by
  rw [hSurv (s + t), hSurv s]
  have hcoe : ((s + t : NNReal) : Real) = (s : Real) + (t : Real) := by
    push_cast
    ring
  rw [hcoe]
  exact Kyprianou.Ch06.Bridges.survivalMulFactorV2 q (s : Real) (t : Real)
