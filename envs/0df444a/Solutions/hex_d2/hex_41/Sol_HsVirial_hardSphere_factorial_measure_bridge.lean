-- Prove2me | solution 1 for HsVirial.hardSphere_factorial_measure_bridge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:57.800343+00:00
-- url     : https://prove2.me/submissions/a96ab3f7-f8d0-4ac3-8842-ef987a76cb38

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
theorem _root_.solution {k d : Nat}
    [LinearOrder (Sym2 (Fin (k + 1)))]
    [MeasurableSpace (AnchoredHSConfiguration k d)]
    (μ : Measure (AnchoredHSConfiguration k d))
    (hmeas : ∀ T ∈ treeUniverse (V := Fin (k + 1)),
      MeasurableSet (nbcRegion (V := Fin (k + 1))
        (hardSphereActive (k := k) (d := d)) T)) :
    ((Fintype.card (Fin (k + 1))).factorial : ℝ≥0∞) *
        absClusterCoefficient μ (hardSphereActive (k := k) (d := d)) =
      ∑ T ∈ treeUniverse (V := Fin (k + 1)),
      μ (nbcRegion (V := Fin (k + 1))
        (hardSphereActive (k := k) (d := d)) T) := by
  exact factorial_mul_absClusterCoefficient
    (V := Fin (k + 1)) (X := AnchoredHSConfiguration k d) μ
      (hardSphereActive (k := k) (d := d)) hmeas
end HsVirial
