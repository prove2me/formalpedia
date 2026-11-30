-- Prove2me | Theorems.hex_2f.hex_bb.Thm_Section4_FiniteHalfspace_isClosed_halfspace
-- name    : Section4.FiniteHalfspace.isClosed_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:11.563831+00:00
-- url     : https://prove2.me/theorems/2fbb7240-0f2d-55c1-8224-2c56960c5921
-- title:
--   Finite Halfspace: is Closed halfspace
-- statement:
--   The Finite Halfspace construction uses the is Closed halfspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L66-L68
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L66-L68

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

theorem Section4.FiniteHalfspace.isClosed_halfspace (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (n : ℕ) :
    IsClosed (halfspace e b n) := by sorry
