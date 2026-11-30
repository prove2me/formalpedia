-- Prove2me | Theorems.hex_1c.hex_13.Thm_Kyprianou_Ch06_WorkerC1_fixedRawGreedyMeshFormula
-- name    : Kyprianou.Ch06.WorkerC1.fixedRawGreedyMeshFormula
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:32.344971+00:00
-- url     : https://prove2.me/theorems/1c13aff1-9f80-5349-b600-8eb9e061f301
-- title:
--   Fixed raw greedy mesh formula on arbitrary Lévy probability spaces
-- statement:
--   For any real Lévy probability space, complete or otherwise, the same explicit rational weak-contact formula based on a fixed countable dense set defines measurable raw greedy mesh epochs agreeing almost surely with the actual strict delayed contact recursion.
-- source:
--   Kyprianou (2006), Theorem 6.7, common measurable path representation.

import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d1.hex_c2.Thm_Kyprianou_Ch06_WorkerC1_rawGreedyMeshFunctional
import Theorems.hex_82.hex_5c.Thm_Kyprianou_Ch06_WorkerC1_realLevyOfEqualRawPathLaw
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.fixedRawGreedyMeshFormula
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (D0 : Set NNReal) (hDc : D0.Countable) (hDd : Dense D0) (hD0 : (0 : NNReal) ∈ D0)
    (d : Nat → NNReal) :
    let g (t : NNReal) (z : NNReal → Real) := max (⨆ u : {u : NNReal // u ∈ D0 ∧ u ≤ t}, z u.1) (z t)
    let G (q : ℚ≥0) (z : NNReal → Real) : WithTop NNReal :=
      ⨆ n : Nat, ⨅ r : ℚ≥0,
        if (q : NNReal) ≤ (r : NNReal) ∧ -(1 / ((n : Real)+1)) < z (r : NNReal) - g (r : NNReal) z
        then ((r : NNReal) : WithTop NNReal) else ⊤
    let H (n : Nat) : Nat → (NNReal → Real) → WithTop NNReal :=
      Nat.rec (fun _ => 0) (fun _ prev z => ⨅ q : ℚ≥0,
        if prev z + (d n : WithTop NNReal) < ((q : NNReal) : WithTop NNReal) then G q z else ⊤)
    (∀ n i, Measurable (H n i)) ∧
      (∀ᵐ w ∂P, ∀ n i, H n i (fun t => X t w) =
        Nat.rec (0 : WithTop NNReal)
          (fun _ prev => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
            {r | prev + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧ r ∈ MaximumContactTimes X w})) i) := by
  sorry
