-- Prove2me | solution 1 for GaussianMeasure.measurable_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:15:39.909543+00:00
-- url     : https://prove2.me/submissions/1f0d3da2-b77c-4882-89c1-a7f8273222f0

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators
open GaussianMeasure
variable {n : ℕ}
namespace GaussianMeasure
theorem _root_.solution (i : Fin n) : Measurable (fun w : Fin n → ℝ => w i) :=
  measurable_pi_apply i
end GaussianMeasure
