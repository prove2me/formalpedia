-- Prove2me | solution 1 for MarkovProcess.ContinuousPath.isBoundedCylinder_of_mem_coordinateSubalgebra
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-30T12:33:09.752072+00:00
-- url     : https://prove2.me/submissions/5c6cebef-7699-4c73-b2d3-08fbf5a619b4

import Definitions.hex_e4.hex_46.Def_MarkovProcess_V3H_FiniteTime_FiniteProductStoneWeierstrass_f57e156f
import Definitions.hex_db.hex_3d.Def_MarkovProcess_V3H_Main_4d46965d
import Definitions.hex_32.hex_e0.Def_MarkovProcess_V3H_Trajectory_CylinderAlgebra_cdb093fb
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNReal.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Encodable
import Mathlib.Logic.Denumerable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Order.Fin.Basic
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation
import Mathlib.Probability.Kernel.Composition.CompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.KernelLemmas
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UrysohnsLemma
import Theorems.hex_8d.hex_90.Thm_MarkovProcess_ContinuousPath_finsetRestrict_finsetEvaluation

/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Cylinder test functions on continuous-path space

A *cylinder* functional of a continuous path reads the path at finitely many times and applies a
bounded continuous function to the values there.  These functionals form an algebra, they
separate points of path space (two distinct continuous paths differ at some time, and functions
vanishing at infinity separate the two values), and therefore, by Stone--Weierstrass, they are
uniformly dense on every compact set of paths.

The approximation is stated in the form that a tightness argument consumes: given a bounded
continuous functional `F` and a compact set of paths `K`, there is a *bounded* cylinder functional
that is uniformly `eps`-close to `F` on `K` and whose norm exceeds `‖F‖` by at most `eps`.  The
norm control matters, because the approximation error off `K` is paid for by the total mass
outside `K` times the sum of the two norms; without it the argument would be circular.

Main results:

* `MarkovProcess.ContinuousPath.IsBoundedCylinder`, the cylinder property, closed under sums,
  products and constants;
* `MarkovProcess.ContinuousPath.coordinateSubalgebra`, the generated algebra of test functions,
  with `coordinateSubalgebra_separatesPoints` and
  `isBoundedCylinder_of_mem_coordinateSubalgebra`;
* `MarkovProcess.ContinuousPath.exists_boundedCylinder_approx`, the Stone--Weierstrass
  approximation with norm control.

Nothing here mentions a probability law, and no continuity in a starting point is asserted.
-/

set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open scoped BoundedContinuousFunction NNReal ZeroAtInfty

namespace MarkovProcess

namespace ContinuousPath

section Cylinder

variable {alpha : Type*} [TopologicalSpace alpha]







theorem isBoundedCylinder_const (c : ℝ) :
    IsBoundedCylinder (alpha := alpha) fun _ ↦ c :=
  ⟨∅, BoundedContinuousFunction.const _ c, fun _ ↦ rfl⟩

theorem IsBoundedCylinder.add {G H : ContinuousPath alpha → ℝ} (hG : IsBoundedCylinder G)
    (hH : IsBoundedCylinder H) : IsBoundedCylinder fun omega ↦ G omega + H omega := by
  obtain ⟨I, g, hg⟩ := hG
  obtain ⟨J, h, hh⟩ := hH
  refine ⟨I ∪ J,
    g.compContinuous (finsetRestrict (alpha := alpha) Finset.subset_union_left) +
      h.compContinuous (finsetRestrict (alpha := alpha) Finset.subset_union_right),
    fun omega ↦ ?_⟩
  simp only [BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.compContinuous_apply, finsetRestrict_finsetEvaluation]
  rw [hg, hh]

theorem IsBoundedCylinder.mul {G H : ContinuousPath alpha → ℝ} (hG : IsBoundedCylinder G)
    (hH : IsBoundedCylinder H) : IsBoundedCylinder fun omega ↦ G omega * H omega := by
  obtain ⟨I, g, hg⟩ := hG
  obtain ⟨J, h, hh⟩ := hH
  refine ⟨I ∪ J,
    g.compContinuous (finsetRestrict (alpha := alpha) Finset.subset_union_left) *
      h.compContinuous (finsetRestrict (alpha := alpha) Finset.subset_union_right),
    fun omega ↦ ?_⟩
  simp only [BoundedContinuousFunction.mul_apply,
    BoundedContinuousFunction.compContinuous_apply, finsetRestrict_finsetEvaluation]
  rw [hg, hh]

theorem isBoundedCylinder_coordinate (t : ℝ≥0) (f : C₀(alpha, ℝ)) :
    IsBoundedCylinder fun omega : ContinuousPath alpha ↦ f (omega t) :=
  ⟨{t}, f.toBCF.compContinuous
      ⟨fun path ↦ path ⟨t, Finset.mem_singleton_self t⟩, continuous_apply _⟩, fun _ ↦ rfl⟩







end Cylinder

section Approximation

variable {alpha : Type*} [MetricSpace alpha] [LocallyCompactSpace alpha]



end Approximation

end ContinuousPath

end MarkovProcess


open MarkovProcess
open MarkovProcess.ContinuousPath
/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/-!
# Cylinder test functions on continuous-path space

A *cylinder* functional of a continuous path reads the path at finitely many times and applies a
bounded continuous function to the values there.  These functionals form an algebra, they
separate points of path space (two distinct continuous paths differ at some time, and functions
vanishing at infinity separate the two values), and therefore, by Stone--Weierstrass, they are
uniformly dense on every compact set of paths.

The approximation is stated in the form that a tightness argument consumes: given a bounded
continuous functional `F` and a compact set of paths `K`, there is a *bounded* cylinder functional
that is uniformly `eps`-close to `F` on `K` and whose norm exceeds `‖F‖` by at most `eps`.  The
norm control matters, because the approximation error off `K` is paid for by the total mass
outside `K` times the sum of the two norms; without it the argument would be circular.

Main results:

* `MarkovProcess.ContinuousPath.IsBoundedCylinder`, the cylinder property, closed under sums,
  products and constants;
* `MarkovProcess.ContinuousPath.coordinateSubalgebra`, the generated algebra of test functions,
  with `coordinateSubalgebra_separatesPoints` and
  `isBoundedCylinder_of_mem_coordinateSubalgebra`;
* `MarkovProcess.ContinuousPath.exists_boundedCylinder_approx`, the Stone--Weierstrass
  approximation with norm control.

Nothing here mentions a probability law, and no continuity in a starting point is asserted.
-/

open scoped BoundedContinuousFunction NNReal ZeroAtInfty




variable {alpha : Type*} [TopologicalSpace alpha]

















namespace MarkovProcess.ContinuousPath

end MarkovProcess.ContinuousPath
open MarkovProcess.ContinuousPath
theorem solution {G : C(ContinuousPath alpha, ℝ)}
    (hG : G ∈ coordinateSubalgebra alpha) :
    IsBoundedCylinder fun omega ↦ G omega := by
  induction hG using Algebra.adjoin_induction with
  | mem G hGmem =>
      obtain ⟨t, f, rfl⟩ := hGmem
      exact isBoundedCylinder_coordinate t f
  | algebraMap r =>
      have hconst : (fun omega : ContinuousPath alpha ↦
          (algebraMap ℝ C(ContinuousPath alpha, ℝ) r) omega) = fun _ ↦ r := by
        funext omega
        simp
      rw [hconst]
      exact isBoundedCylinder_const r
  | add G H _ _ ihG ihH => exact ihG.add ihH
  | mul G H _ _ ihG ihH => exact ihG.mul ihH
