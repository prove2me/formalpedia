-- Prove2me | solution 1 for HsVirial.measurePreserving_hardSphereScalarShear
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:34.995275+00:00
-- url     : https://prove2.me/submissions/c2a68164-4f7f-4db6-9780-a5c62dd7db41

import Definitions.hex_4c.hex_4d.Def_HardSphereFork
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_ad.hex_08.Def_HardSphereTree

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (parent child : ι) (hpc : parent ≠ child) :
    MeasurePreserving (hardSphereScalarShear parent child hpc)
      (volume : Measure (ι → ℝ)) (volume : Measure (ι → ℝ)) := by
  exact Real.volume_preserving_transvectionStruct
    { i := child, j := parent, hij := hpc.symm, c := (-1 : ℝ) }
end HsVirial
