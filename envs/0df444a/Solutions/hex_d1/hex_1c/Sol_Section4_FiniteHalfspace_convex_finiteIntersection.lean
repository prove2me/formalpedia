-- Prove2me | solution 1 for Section4.FiniteHalfspace.convex_finiteIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:48:14.559706+00:00
-- url     : https://prove2.me/submissions/6c806900-ce9b-4291-bad1-108f9ad5cb43

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_09.hex_f2.Thm_Section4_FiniteHalfspace_convex_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (I : Finset ℕ) :
    Convex ℝ (finiteIntersection e b I) := by
  rw [show finiteIntersection e b I = ⋂ n : {n // n ∈ I}, halfspace e b n by
    ext v
    simp [finiteIntersection]]
  exact convex_iInter fun n ↦ convex_halfspace e b n
end Section4.FiniteHalfspace
