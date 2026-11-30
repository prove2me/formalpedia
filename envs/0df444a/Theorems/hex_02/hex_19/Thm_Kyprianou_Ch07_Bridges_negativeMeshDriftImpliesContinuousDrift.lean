-- Prove2me | Theorems.hex_02.hex_19.Thm_Kyprianou_Ch07_Bridges_negativeMeshDriftImpliesContinuousDrift
-- name    : Kyprianou.Ch07.Bridges.negativeMeshDriftImpliesContinuousDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:57:50.623263+00:00
-- url     : https://prove2.me/theorems/02194bb6-12d0-5aca-9298-a87c8d8fb214
-- title:
--   Negative divergence on a positive mesh implies continuous-time negative divergence
-- statement:
--   Round every sample time up to the next point of the positive mesh. Compact-range tightness gives a uniform positive probability of a bounded remaining increment. The countable first-crossing bound therefore controls a late dense-grid crossing by a late crossing on the original mesh. Since the mesh drifts down, the probability of arbitrarily late crossings is zero. Right-continuity extends the eventual dense-grid bounds to all physical times, proving continuous-time drift.
-- source:
--   Kyprianou (2006), Theorem 7.1; continuous-time interpolation.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.negativeMeshDriftImpliesContinuousDrift {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) (hh : 0<h)
    (hS : ∀ᵐ w ∂P, Tendsto (fun n : Nat => X ((n:NNReal)*h) w) atTop atBot) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot := by
  sorry
