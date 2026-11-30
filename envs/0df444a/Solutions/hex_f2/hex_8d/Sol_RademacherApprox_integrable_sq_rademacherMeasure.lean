-- Prove2me | solution 1 for RademacherApprox.integrable_sq_rademacherMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:26.488833+00:00
-- url     : https://prove2.me/submissions/dbfe2bac-0dee-4617-bc00-d56a04d89c74

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
namespace RademacherApprox
theorem _root_.solution : Integrable (fun x => x^2) rademacherMeasure := by
  simp only [rademacherMeasure]
  apply Integrable.add_measure
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
end RademacherApprox
