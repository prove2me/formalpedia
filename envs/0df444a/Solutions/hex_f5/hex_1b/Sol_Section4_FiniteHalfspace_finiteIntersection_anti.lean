-- Prove2me | solution 1 for Section4.FiniteHalfspace.finiteIntersection_anti
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:47:22.685913+00:00
-- url     : https://prove2.me/submissions/e84f79e6-ffc1-4426-99c6-942333c25236

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace

set_option autoImplicit false
open Filter Metric Set
open scoped Topology
open Section4 Section4.FiniteHalfspace
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Section4.FiniteHalfspace
theorem _root_.solution (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    {I J : Finset ℕ} (hIJ : I ⊆ J) :
    finiteIntersection e b J ⊆ finiteIntersection e b I := by
  intro v hv n hn
  exact hv n (hIJ hn)
end Section4.FiniteHalfspace
