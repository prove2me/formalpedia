-- Prove2me | Theorems.hex_1e.hex_b6.Thm_Kyprianou_Ch06_WorkerC_locallyFiniteContactClockPaths
-- name    : Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:11:42.050071+00:00
-- url     : https://prove2.me/theorems/1eb6164b-f666-5855-a9d3-dd07330943b7
-- title:
--   Locally finite contact counts and marked clock paths
-- statement:
--   For locally finite positive contact times, the count and nonnegative marked sum are nondecreasing, start at the initial count and mark, and are locally constant to the right.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.7(ii).

import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Separation.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.locallyFiniteContactClockPaths (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) :
    let n := fun t : NNReal => (C ∩ Ioc 0 t).ncard
    let L := fun t : NNReal => ∑ i ∈ Finset.range (n t + 1), M i
    Monotone n ∧ n 0 = 0 ∧ Monotone L ∧ L 0 = M 0 ∧
      ∀ t : NNReal, ∀ᶠ u in nhdsWithin t (Ici t), n u = n t ∧ L u = L t := by
  sorry
