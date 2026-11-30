-- Prove2me | Theorems.hex_18.hex_20.Thm_Section4_FiniteHalfspace_isClosed_fullIntersection
-- name    : Section4.FiniteHalfspace.isClosed_fullIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:19.761843+00:00
-- url     : https://prove2.me/theorems/1820aa80-31f5-4f04-a9bc-14fc468528e0
-- title:
--   Finite Halfspace: is Closed full Intersection
-- statement:
--   The Finite Halfspace construction uses the is Closed full Intersection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L97-L102
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L97-L102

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

theorem Section4.FiniteHalfspace.isClosed_fullIntersection (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) :
    IsClosed (fullIntersection e b) := by sorry
