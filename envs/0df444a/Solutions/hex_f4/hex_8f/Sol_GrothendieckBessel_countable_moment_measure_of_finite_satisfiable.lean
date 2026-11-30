-- Prove2me | solution 1 for GrothendieckBessel.countable_moment_measure_of_finite_satisfiable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:44:49.364403+00:00
-- url     : https://prove2.me/submissions/8e359c5f-2947-4a5e-92d8-67965eca839f

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_6d.hex_60.Thm_GrothendieckBessel_moment_constraints_all_nonempty_of_finite

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hfinite : ∀ S : Finset (J × J),
      (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty) :
    ∃ μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J),
      ∀ j k,
        ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) =
          h j k := by
  rcases moment_constraints_all_nonempty_of_finite h hfinite with ⟨μ, hμ⟩
  refine ⟨μ, ?_⟩
  intro j k
  exact show μ ∈ momentConstraint h j k from (mem_iInter.mp hμ (j, k))
end GrothendieckBessel
