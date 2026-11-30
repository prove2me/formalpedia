-- Prove2me | solution 1 for RademacherApprox.IndepRademacherSeq.integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:11.013768+00:00
-- url     : https://prove2.me/submissions/30dcf716-13e6-4036-9c81-2d345e02ece1

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_e0.hex_cf.Thm_RademacherApprox_integrable_id_rademacherMeasure

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open RademacherApprox
variable {Ω : Type*} [MeasurableSpace Ω]
variable (Ω : Type*) [MeasurableSpace Ω]
variable {Ω}
variable {P : ProbabilityMeasure Ω}
namespace RademacherApprox
namespace IndepRademacherSeq
theorem _root_.solution (seq : IndepRademacherSeq Ω P) (i : ℕ) :
    Integrable (seq.ε i) (↑P) := by
  -- Use the fact that P.map ε_i = rademacherMeasure and id is integrable on rademacherMeasure
  have h := seq.isRademacher i
  have him := integrable_map_measure (μ := ↑P) aestronglyMeasurable_id (seq.measurable i).aemeasurable
  rw [h] at him
  exact him.mp integrable_id_rademacherMeasure
end IndepRademacherSeq
end RademacherApprox
