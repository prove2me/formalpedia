-- Prove2me | Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
-- name    : Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:38:52.347397+00:00
-- url     : https://prove2.me/theorems/0cdbc6cd-08df-5133-8755-e9ecdb6aee73
-- title:
--   Finite positive contact-count thresholds are attained exactly
-- statement:
--   For a locally finite set of positive contact times, a finite threshold time for the nth contact is a strictly positive contact, has count exactly n and every earlier time has smaller count.
-- source:
--   Kyprianou (2006), Theorem 6.10, discrete marked clock construction.

import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.finiteContactThresholdAttained (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (n : Nat) (hn : 0 < n) (u : NNReal)
    (hu : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
      {t | n ≤ (C ∩ Ioc 0 t).ncard}) = (u : WithTop NNReal)) :
    0 < u ∧ u ∈ C ∧ (C ∩ Ioc 0 u).ncard = n ∧
      ∀ v : NNReal, v < u → (C ∩ Ioc 0 v).ncard < n := by
  sorry
