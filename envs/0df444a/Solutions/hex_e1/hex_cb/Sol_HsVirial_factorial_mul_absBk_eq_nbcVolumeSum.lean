-- Prove2me | solution 1 for HsVirial.factorial_mul_absBk_eq_nbcVolumeSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:44.891513+00:00
-- url     : https://prove2.me/submissions/8a49df81-8879-4962-921d-fbaac8ad494b

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Theorems.hex_b9.hex_f4.Thm_HsVirial_factorial_mul_absClusterCoefficient

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (active : X → Sym2 V → Bool)
    (hmeas : ∀ T ∈ treeUniverse, MeasurableSet (nbcRegion active T)) :
    ((Fintype.card V).factorial : ℝ≥0∞) * absBk μ active =
      ∑ T ∈ treeUniverse, nbcRegionVolume μ active T := by
  exact factorial_mul_absClusterCoefficient μ active hmeas
end HsVirial
