-- Prove2me | solution 1 for GaussianSobolevReal.contDiff_fromE1Fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:48:42.651007+00:00
-- url     : https://prove2.me/submissions/4b520cdf-b3b5-4728-8215-bc337e931d6f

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
theorem _root_.solution (g : GaussianSobolev.E 1 → ℝ) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fromE1Fun g) := by
  unfold fromE1Fun
  exact hg.comp linearIsometryEquivE1Real.symm.contDiff
end GaussianSobolevReal
