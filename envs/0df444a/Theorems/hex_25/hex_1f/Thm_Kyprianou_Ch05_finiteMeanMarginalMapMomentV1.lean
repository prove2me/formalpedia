-- Prove2me | Theorems.hex_25.hex_1f.Thm_Kyprianou_Ch05_finiteMeanMarginalMapMomentV1
-- name    : Kyprianou.Ch05.finiteMeanMarginalMapMomentV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T08:15:10.606909+00:00
-- url     : https://prove2.me/theorems/251f0c39-2867-4c1a-8284-03ddce7fa6d6
-- title:
--   Equal marginal laws transfer integrability and nonnegative moment
-- statement:
--   Equal marginal laws transfer integrability and nonnegative moment
-- source:
--   Kyprianou (2006), Theorem 5.7 and solution to Exercise 5.1; canonical Poisson first moment.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.finiteMeanMarginalMapMomentV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    (Y : Omega → Real) (X : Lambda → Real)
    (hY : AEMeasurable Y P) (hX : AEMeasurable X Q)
    (hLaw : P.map Y = Q.map X) (hInt : Integrable Y P) :
    Integrable X Q ∧
      (∫⁻ w, ENNReal.ofReal (Y w) ∂P) = ∫⁻ w, ENNReal.ofReal (X w) ∂Q := by sorry
