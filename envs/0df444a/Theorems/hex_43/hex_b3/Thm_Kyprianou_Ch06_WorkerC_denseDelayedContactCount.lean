-- Prove2me | Theorems.hex_43.hex_b3.Thm_Kyprianou_Ch06_WorkerC_denseDelayedContactCount
-- name    : Kyprianou.Ch06.WorkerC.denseDelayedContactCount
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:23:43.074122+00:00
-- url     : https://prove2.me/theorems/43b3924c-dbe3-5124-8574-7c00806a714b
-- title:
--   Contact counts from countably many delayed exact contacts
-- statement:
--   For a locally finite contact set and a positive countable dense family of delays with attained finite delayed contacts, the count up to any horizon is characterised by distinct delayed contacts before that horizon.
-- source:
--   Kyprianou (2006), Theorem 6.10 marked-clock case

import Theorems.hex_4b.hex_9e.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactsFromDenseDelays
import Theorems.hex_0c.hex_db.Thm_Kyprianou_Ch06_WorkerC_finiteContactThresholdAttained
import Mathlib.Data.Fintype.Card
open Set Function
open scoped NNReal
set_option autoImplicit false

/-- Distinct attained delayed contacts recover the locally finite contact count
from a countable dense family of positive delays. -/

theorem Kyprianou.Ch06.WorkerC.denseDelayedContactCount (C : Set NNReal) (d : Nat → NNReal)
    (hd : Dense (range d)) (hpos : ∀ j, 0 < d j)
    (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (T : NNReal) (k : Nat) :
    let R : Nat → WithTop NNReal := fun j =>
      sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | d j ≤ t ∧ t ∈ C})
    (∀ j, R j ≠ ⊤ → (R j).untopD 0 ∈ C ∧ d j ≤ (R j).untopD 0) →
    (k ≤ (C ∩ Ioc 0 T).ncard ↔ ∃ z : Fin k → Nat,
      Injective (fun i => R (z i)) ∧ ∀ i, R (z i) ≤ (T : WithTop NNReal)) := by
  sorry
