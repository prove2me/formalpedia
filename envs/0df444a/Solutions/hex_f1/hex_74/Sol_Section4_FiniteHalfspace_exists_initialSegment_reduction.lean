-- Prove2me | solution 1 for Section4.FiniteHalfspace.exists_initialSegment_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:27.38769+00:00
-- url     : https://prove2.me/submissions/d55005a4-cbbe-4b1f-afe6-cf568ea5db89

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_49.hex_12.Thm_Section4_FiniteHalfspace_fullIntersection_subset_finiteIntersection
import Theorems.hex_f5.hex_1b.Thm_Section4_FiniteHalfspace_finiteIntersection_anti
import Theorems.hex_18.hex_f1.Thm_Section4_FiniteHalfspace_exists_finite_reduction

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0)
    (htail : EventuallyContainsClosedBalls e b) :
    ∃ N : ℕ,
      Bornology.IsBounded (finiteIntersection e b (Finset.range N)) ∧
        finiteIntersection e b (Finset.range N) = fullIntersection e b := by
  obtain ⟨I, hboundedI, hIfull⟩ := exists_finite_reduction e b hdetect htail
  obtain ⟨N, hIN⟩ := I.exists_nat_subset_range
  have hboundedN : Bornology.IsBounded (finiteIntersection e b (Finset.range N)) :=
    hboundedI.subset (finiteIntersection_anti e b hIN)
  refine ⟨N, hboundedN, Set.Subset.antisymm ?_ ?_⟩
  · exact (finiteIntersection_anti e b hIN).trans_eq hIfull
  · exact fullIntersection_subset_finiteIntersection e b (Finset.range N)
end Section4.FiniteHalfspace
