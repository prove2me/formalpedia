-- Prove2me | solution 1 for GaussianSobolevReal.fromE1Fun_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:49:26.516449+00:00
-- url     : https://prove2.me/submissions/eea3b057-30c5-44d2-b06a-1f740a6aa6e4

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolevReal
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
namespace GaussianSobolevReal
theorem _root_.solution (g h : GaussianSobolev.E 1 → ℝ) :
    fromE1Fun (g - h) = fromE1Fun g - fromE1Fun h := by
  ext x
  simp only [fromE1Fun, Pi.sub_apply, Function.comp_apply]
end GaussianSobolevReal
