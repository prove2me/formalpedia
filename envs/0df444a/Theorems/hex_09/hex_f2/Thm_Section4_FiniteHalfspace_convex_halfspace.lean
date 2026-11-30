-- Prove2me | Theorems.hex_09.hex_f2.Thm_Section4_FiniteHalfspace_convex_halfspace
-- name    : Section4.FiniteHalfspace.convex_halfspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:47:17.525354+00:00
-- url     : https://prove2.me/theorems/09f21720-f280-5bed-be32-d54b3361676a
-- title:
--   Finite Halfspace: convex halfspace
-- statement:
--   The Finite Halfspace construction uses the convex halfspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L70-L79
-- source:
--   https://github.com/jenkins-byu/nonnegativity-cutoffs-lean/blob/b3217f0e8367a677426daa461f8f79953532d80c/Section4/FiniteHalfspace.lean#L70-L79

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

theorem Section4.FiniteHalfspace.convex_halfspace (e : ℕ → ℝ) (b : ℕ → V →L[ℝ] ℝ) (n : ℕ) :
    Convex ℝ (halfspace e b n) := by sorry
