-- Prove2me | Theorems.hex_18.hex_f1.Thm_Section4_FiniteHalfspace_exists_finite_reduction
-- name    : Section4.FiniteHalfspace.exists_finite_reduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:08.248598+00:00
-- url     : https://prove2.me/theorems/18f18f1d-8b73-4364-a0e5-ffdfa455f57e
-- title:
--   Finite Halfspace: exists finite reduction
-- statement:
--   The generic finite-reduction theorem used by the planned Section 4 formalization.
--
--   The first hypothesis says that the homogeneous linear parts detect every nonzero direction by
--   a strict negative value.  The second says that, on every fixed bounded region, all sufficiently
--   late affine inequalities hold automatically.  The conclusion gives an actual finite set of
--   indices whose intersection is bounded and equals the full countable intersection.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L207-L232
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L207-L232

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

theorem Section4.FiniteHalfspace.exists_finite_reduction [FiniteDimensional ℝ V]
    (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ)
    (hdetect : ∀ v : V, v ≠ 0 → ∃ n, b n v < 0)
    (htail : EventuallyContainsClosedBalls e b) :
    ∃ I : Finset ℕ,
      Bornology.IsBounded (finiteIntersection e b I) ∧
        finiteIntersection e b I = fullIntersection e b := by sorry
