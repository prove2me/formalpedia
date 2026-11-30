-- Prove2me | Theorems.hex_2c.hex_cc.Thm_OAI_MetricEntropyDuality_absRowHull_symmetric
-- name    : OAI.MetricEntropyDuality.absRowHull_symmetric
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T22:10:08.131038+00:00
-- url     : https://prove2.me/theorems/2ccc99d0-7ac1-44c6-8eda-e2e8d0a80e36
-- title:
--   The absolute row hull is centrally symmetric
-- statement:
--   For a matrix $g:Y\times X\to\mathbb R$, let $H=\mathrm{conv}\{\pm g(\cdot,x):x\in X\}\subseteq\mathbb R^Y$ be the absolute row hull. Then for every $z\in\mathbb R^Y$,
--   $$
--   z\in H\iff-z\in H .
--   $$
--
--   This symmetry is one of the requirements for the matrix body to be a symmetric convex body.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Analysis/MetricEntropy/ConvexBody.lean#L71-L87

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.ENat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Definitions.hex_bf.hex_6a.Def_MetricEntropyDuality
import Definitions.hex_c5.hex_81.Def_OAI_Analysis_MetricEntropy_FormDimension
import Definitions.hex_bc.hex_37.Def_OAI_Analysis_MetricEntropy_Parameters
import Definitions.hex_33.hex_1d.Def_OAI_Analysis_MetricEntropy_SymmetricIndex
import Definitions.hex_94.hex_40.Def_OAI_Analysis_MetricEntropy_SymmetricForms
import Definitions.hex_1f.hex_c1.Def_OAI_Analysis_MetricEntropy_Basic
import Definitions.hex_61.hex_8f.Def_OAI_Analysis_MetricEntropy_EntropyPair

open OAI OAI.MetricEntropyDuality
universe uι uX uY
open scoped Pointwise
variable {X : Type uX} {Y : Type uY} (g : Y → X → ℝ)

theorem OAI.MetricEntropyDuality.absRowHull_symmetric (z : RealSpace Y) :
    z ∈ absRowHull g ↔ -z ∈ absRowHull g := by sorry
