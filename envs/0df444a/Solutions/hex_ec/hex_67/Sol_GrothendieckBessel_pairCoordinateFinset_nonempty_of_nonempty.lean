-- Prove2me | solution 1 for GrothendieckBessel.pairCoordinateFinset_nonempty_of_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:17:48.057131+00:00
-- url     : https://prove2.me/submissions/8070f7de-cd1c-40d4-ac18-94fe47b1889e

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_63.hex_56.Thm_GrothendieckBessel_pairCoordinateFinset_fst_mem

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [DecidableEq J] {S : Finset (J × J)}
    (hS : S.Nonempty) :
    (pairCoordinateFinset S).Nonempty := by
  rcases hS with ⟨p, hp⟩
  exact ⟨p.1, pairCoordinateFinset_fst_mem hp⟩
end GrothendieckBessel
