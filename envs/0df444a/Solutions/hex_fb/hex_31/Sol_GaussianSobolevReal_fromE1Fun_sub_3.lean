-- Prove2me | solution 3 for GaussianSobolevReal.fromE1Fun_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:28.180626+00:00
-- url     : https://prove2.me/submissions/90430de9-fa17-44cb-bf6e-c64983138a2b

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
theorem solution (g h : GaussianSobolev.E 1 → ℝ) :
    fromE1Fun (g - h) = fromE1Fun g - fromE1Fun h := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fromE1Fun; first | rfl | ring | abel | norm_num | simp_all | grind)
