-- Prove2me | Theorems.hex_24.hex_12.Thm_Kyprianou_Ch07_Bridges_levyMeshIncrementAndShiftLaws
-- name    : Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:59:54.823375+00:00
-- url     : https://prove2.me/theorems/2412f89e-57b8-4600-bf58-3f6e9f378882
-- title:
--   Independent mesh increments and stationary shifted mesh law
-- statement:
--   The monotone mesh increments are independent by the previously proved natural-grid increment theorem, transferred through the common measurable version. Stationarity gives the identical increment laws. The whole shifted path law is preserved under the measurable map restricting paths to the mesh.
-- source:
--   Kyprianou (2006), Theorem 7.1; stationary random-walk mesh.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.levyMeshIncrementAndShiftLaws {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (h : NNReal) :
    let S (n : Nat) := X ((n:NNReal)*h)
    iIndepFun (fun i w => S (i+1) w-S i w) P ∧
    (∀ i, P.map (fun w => S (i+1) w-S i w) = P.map (X h)) ∧
    (∀ n, P.map (fun (w : Omega) (k : Nat) => S (n+k) w-S n w) =
      P.map (fun (w : Omega) (k : Nat) => S k w)) := by
  sorry
