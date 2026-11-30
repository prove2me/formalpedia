-- Prove2me | solution 1 for HsVirial.testBallIntersection_image_linearIsometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:48:00.855121+00:00
-- url     : https://prove2.me/submissions/0579763b-070b-4931-b6db-e076ff36d256

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution
    (R : HS3 ≃ₗᵢ[ℝ] HS3) (d : HS3) :
    R '' (ball (0 : HS3) 1 ∩ ball d 1) =
      ball (R 0) 1 ∩ ball (R d) 1 := by
  rw [image_inter R.injective, R.image_ball, R.image_ball]
end HsVirial
