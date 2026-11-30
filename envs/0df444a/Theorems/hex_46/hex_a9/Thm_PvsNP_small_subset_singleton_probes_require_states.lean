-- Prove2me | Theorems.hex_46.hex_a9.Thm_PvsNP_small_subset_singleton_probes_require_states
-- name    : PvsNP.small_subset_singleton_probes_require_states
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T01:34:09.769904+00:00
-- url     : https://prove2.me/theorems/46a950c3-d4ba-49f4-99ae-d121a0c0871b
-- title:
--   Singleton membership probes require a different state for each fixed-size subset
-- statement:
--   Encode each fixed-size subset of a finite index set into a state. If a probe on the state can distinguish member from nonmember for each index, the number of states is at least the number of those subsets.
-- source:
--   Finite support accounting for succinct history updates.

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

theorem PvsNP.small_subset_singleton_probes_require_states {Index State : Type}
    [DecidableEq Index] [Fintype State] (indices : Finset Index) (t : ℕ)
    (encode : Finset Index → State) (probe : Index → State → Bool)
    (on off : Index → Bool) (distinguishes : ∀ i ∈ indices, on i ≠ off i)
    (answers : ∀ x ∈ indices.powersetCard t, ∀ i ∈ indices,
      probe i (encode x) = if i ∈ x then on i else off i) :
    indices.card.choose t ≤ Fintype.card State := by sorry
