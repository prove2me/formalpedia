-- Prove2me | Theorems.hex_3d.hex_c1.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshOnCompleteSpaces
-- name    : Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshOnCompleteSpaces
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:14:23.965772+00:00
-- url     : https://prove2.me/theorems/3dc15095-5e6b-59d0-9112-34b227762699
-- title:
--   Common raw greedy mesh functionals for complete Lévy probability laws
-- statement:
--   A single measurable family of raw greedy mesh epochs works simultaneously for every complete probability measure on the given sample space and every real Lévy process under that measure, with the same deterministic sequence of mesh delays.
-- source:
--   Kyprianou Theorem 6.7, canonical contact approximation and strong Markov restart.

import Theorems.hex_75.hex_35.Thm_Kyprianou_Ch06_WorkerC1_canonicalDelayedContactOnCompleteSpace
import Theorems.hex_d1.hex_c2.Thm_Kyprianou_Ch06_WorkerC1_rawGreedyMeshFunctional
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.commonRawGreedyMeshOnCompleteSpaces
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (d : Nat → NNReal) :
    ∃ H : Nat → Nat → (NNReal → Real) → WithTop NNReal,
      (∀ n i, Measurable (H n i)) ∧
      ∀ (Q : Measure Omega) [IsProbabilityMeasure Q] [Q.IsComplete]
        (Y : NNReal → Omega → Real), IsRealLevyProcess Q Y →
        ∀ᵐ w ∂Q, ∀ n i,
          H n i (fun t => Y t w) =
            Nat.rec (0 : WithTop NNReal)
              (fun _ prev => sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
                {r | prev + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
                  r ∈ MaximumContactTimes Y w})) i := by
  sorry
