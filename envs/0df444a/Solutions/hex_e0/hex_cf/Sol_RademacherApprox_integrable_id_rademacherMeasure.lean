-- Prove2me | solution 1 for RademacherApprox.integrable_id_rademacherMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:47.311607+00:00
-- url     : https://prove2.me/submissions/4e750677-4d00-4709-ba8b-e8197f137dbd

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
theorem _root_.solution : Integrable id rademacherMeasure := by
  simp only [rademacherMeasure]
  apply Integrable.add_measure
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
  · apply Integrable.smul_measure _ (by simp)
    apply integrable_dirac
    simp
end RademacherApprox
