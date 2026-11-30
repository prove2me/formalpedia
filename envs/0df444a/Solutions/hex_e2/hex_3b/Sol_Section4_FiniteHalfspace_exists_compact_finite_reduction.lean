-- Prove2me | solution 1 for Section4.FiniteHalfspace.exists_compact_finite_reduction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:31.297496+00:00
-- url     : https://prove2.me/submissions/09a85f11-7490-4a05-b3a4-c66e115928bb

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_57.hex_f4.Thm_Section4_FiniteHalfspace_isClosed_finiteIntersection
import Theorems.hex_d1.hex_1c.Thm_Section4_FiniteHalfspace_convex_finiteIntersection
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
    ∃ I : Finset ℕ,
      IsCompact (finiteIntersection e b I) ∧
        Convex ℝ (finiteIntersection e b I) ∧
          finiteIntersection e b I = fullIntersection e b := by
  obtain ⟨I, hboundedI, hIfull⟩ := exists_finite_reduction e b hdetect htail
  exact ⟨I,
    Metric.isCompact_of_isClosed_isBounded (isClosed_finiteIntersection e b I) hboundedI,
    convex_finiteIntersection e b I, hIfull⟩
end Section4.FiniteHalfspace
