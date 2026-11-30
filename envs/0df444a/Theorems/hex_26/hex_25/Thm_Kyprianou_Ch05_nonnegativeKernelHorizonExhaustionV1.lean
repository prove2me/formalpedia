-- Prove2me | Theorems.hex_26.hex_25.Thm_Kyprianou_Ch05_nonnegativeKernelHorizonExhaustionV1
-- name    : Kyprianou.Ch05.nonnegativeKernelHorizonExhaustionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T18:50:05.531241+00:00
-- url     : https://prove2.me/theorems/26255ce9-c7c2-5b2f-9b41-0de731efb663
-- title:
--   Monotone convergence of expected restricted nonnegative kernels
-- statement:
--   Apply monotone convergence first to the restricted inner integrals, then to their expectations. The scalar sequence converges to its supremum.
-- source:
--   Kyprianou (2006), Chapter 5, Theorem 5.6.

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Complex Topology Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.nonnegativeKernelHorizonExhaustionV1
    {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (Q : Measure Omega) (N : Omega → Measure E)
    (g : Omega → E → ENNReal) (hg : ∀ w, Measurable (g w))
    (S : ℕ → Set E) (hS : ∀ n, MeasurableSet (S n)) (hm : Monotone S)
    (hM : ∀ n, AEMeasurable (fun w => ∫⁻ z in S n, g w z ∂N w) Q) :
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ z in S n, g w z ∂N w ∂Q) atTop
      (nhds (∫⁻ w, ∫⁻ z in ⋃ n, S n, g w z ∂N w ∂Q)) := by
  sorry
