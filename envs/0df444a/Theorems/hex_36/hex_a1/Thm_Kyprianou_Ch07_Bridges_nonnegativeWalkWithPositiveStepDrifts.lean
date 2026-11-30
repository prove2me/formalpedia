-- Prove2me | Theorems.hex_36.hex_a1.Thm_Kyprianou_Ch07_Bridges_nonnegativeWalkWithPositiveStepDrifts
-- name    : Kyprianou.Ch07.Bridges.nonnegativeWalkWithPositiveStepDrifts
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:44.889907+00:00
-- url     : https://prove2.me/theorems/36a1dddc-6aa7-5a76-8f99-b8297a0e8317
-- title:
--   Nonnegative independent stationary increments with a nonzero step force positive drift
-- statement:
--   All increments are nonnegative almost surely by stationarity. A positive increment has a uniform positive margin on an event of positive probability; these events recur by the independent-tail theorem. Each such increment forces a uniform upward drop for the negated walk, because subsequent values are nondecreasing. The deterministic drop lemma then gives divergence to positive infinity.
-- source:
--   Kyprianou (2006), Theorem 7.1; stationary random-walk mesh.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.nonnegativeWalkWithPositiveStepDrifts {Omega : Type} [m0 : MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hm : ∀ n, Measurable (S n))
    (hi : iIndepFun (fun i w => S (i+1) w-S i w) P)
    (hId : ∀ i, P.map (fun w => S (i+1) w-S i w) =
      P.map (fun w => S 1 w-S 0 w))
    (hNonneg : P {w | S 1 w-S 0 w<0}=0)
    (hPos : 0<P {w | 0<S 1 w-S 0 w}) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => S n w) atTop atTop := by
  sorry
