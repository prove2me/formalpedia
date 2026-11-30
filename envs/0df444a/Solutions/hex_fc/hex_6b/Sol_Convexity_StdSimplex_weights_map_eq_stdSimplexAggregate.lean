-- Prove2me | solution 1 for Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:37:31.913825+00:00
-- url     : https://prove2.me/submissions/986c9bca-d079-4e8b-ab19-6cc8f93934a7

module
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Data.Fintype.BigOperators
public import Definitions.hex_33.hex_14.Def_StdSimplexMeasure_Aggregation

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable {ι : Type*} [Fintype ι]
open scoped Classical
open Convexity
open Convexity Convexity.StdSimplex
variable {κ R : Type*} [Fintype κ]
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
namespace Convexity.StdSimplex
theorem _root_.solution (f : ι → κ) (s : StdSimplex R ι) :
    (fun k ↦ (s.map f).weights k) =
      stdSimplexAggregate f (fun i ↦ s.weights i) := by
  change ⇑(Finsupp.mapDomain f s.weights) =
    FunOnFinite.map f (fun i ↦ s.weights i)
  rw [FunOnFinite.map, Finsupp.equivFunOnFinite_symm_coe]
  funext k
  exact (Finsupp.equivFunOnFinite_apply _ k).symm
end Convexity.StdSimplex
