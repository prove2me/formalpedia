-- Prove2me | Theorems.hex_03.hex_50.Thm_Kyprianou_Ch06_WorkerC_markedContactRestartEvaluation
-- name    : Kyprianou.Ch06.WorkerC.markedContactRestartEvaluation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:10:56.605574+00:00
-- url     : https://prove2.me/theorems/03501003-7f05-5123-a3d8-c31ff83885df
-- title:
--   Measurable indexed contact evaluation after a marked clock restart
-- statement:
--   A single measurable path functional extracts the kth subsequent contact time and the corresponding real increment from any anchored restarted marked clock, including infinite subsequent contact times.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_d8.hex_81.Thm_Kyprianou_Ch06_WorkerC_measurableMarkedContactEvaluation
import Theorems.hex_64.hex_0e.Thm_Kyprianou_Ch06_WorkerC_indexedContactRestart
import Theorems.hex_ac.hex_d3.Thm_Kyprianou_Ch06_WorkerC_anchoredMarkedClockRestart
open MeasureTheory Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- A single measurable functional extracts the next indexed contact and
height increment from every restarted anchored marked-clock path. -/

theorem Kyprianou.Ch06.WorkerC.markedContactRestartEvaluation (k : Nat) (hk : 0 < k) :
    ∃ G : (NNReal → Real × Real × NNReal) → WithTop NNReal × Real,
      Measurable G ∧
      ∀ (x : NNReal → Real) (L : NNReal → NNReal) (C : Set NNReal)
        (M : Nat → NNReal),
        (∀ t : NNReal, (C ∩ Ioc 0 t).Finite) →
        (∀ i, 0 < M i) →
        (∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard+1), M i) →
        (∀ t, ContinuousWithinAt x (Ici t) t) →
        ∀ (n : Nat) (u : NNReal),
          sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
            {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal) →
          (C ∩ Ioc 0 u).ncard = n →
          ∀ z : NNReal → Real × Real × NNReal,
            (∀ r, (z r).1 = x (u+r) - x u) →
            (∀ r, (z r).2.2 = L (u+r) - L u) →
            let T := sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
              {t | n+k ≤ (C ∩ Ioc 0 t).ncard})
            T = (u : WithTop NNReal) + (G z).1 ∧
            (∀ v : NNReal, T = (v : WithTop NNReal) →
              (G z).2 = x v - x u) := by
  sorry
