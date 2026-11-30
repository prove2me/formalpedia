-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise421.mulOp_lfp_eq_multiples
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:34:02.507538+00:00
-- url     : https://prove2.me/submissions/773a945b-e3c9-4bf1-a846-a945014f6fd5

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
import Theorems.hex_f6.hex_c9.Thm_Scott1980_Neighborhood_Exercise421_mulOp_monotone
import Theorems.hex_2e.hex_38.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_isFixed
import Theorems.hex_57.hex_d0.Thm_Scott1980_Neighborhood_Exercise414_lfpSet_subset


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414
namespace Scott1980.Neighborhood.Exercise421
theorem _root_.solution (n : ℕ) :
    lfpSet (mulOp n) = {k | ∃ i, k = n * i} := by
  apply Set.Subset.antisymm
  · -- `lfpSet ⊆ multiples`: the multiples form a pre-fixed point.
    have hpre : mulOp n {k | ∃ i, k = n * i} ⊆ {k | ∃ i, k = n * i} := by
      rintro k (rfl | ⟨m, ⟨i, rfl⟩, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨i + 1, by ring⟩
    exact lfpSet_subset (mulOp n) hpre
  · -- `multiples ⊆ lfpSet`: each `n * i` is reached by induction on `i`.
    have hfix : mulOp n (lfpSet (mulOp n)) = lfpSet (mulOp n) :=
      lfpSet_isFixed (mulOp n) (mulOp_monotone n)
    rintro k ⟨i, rfl⟩
    induction i with
    | zero =>
      rw [← hfix]; exact Or.inl (by simp)
    | succ j ih =>
      rw [← hfix]
      exact Or.inr ⟨n * j, ih, by ring⟩
end Scott1980.Neighborhood.Exercise421
