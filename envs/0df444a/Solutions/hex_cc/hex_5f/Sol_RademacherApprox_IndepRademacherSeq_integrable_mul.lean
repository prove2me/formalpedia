-- Prove2me | solution 1 for RademacherApprox.IndepRademacherSeq.integrable_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:38.243878+00:00
-- url     : https://prove2.me/submissions/8a820c08-5873-4322-bcfc-40b1ee4dcdb2

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Probability.Moments.Variance
import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Theorems.hex_ff.hex_f0.Thm_RademacherApprox_IndepRademacherSeq_integrable
import Theorems.hex_95.hex_bd.Thm_RademacherApprox_IndepRademacherSeq_norm_le_one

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
theorem _root_.solution (seq : IndepRademacherSeq Ω P) (i j : ℕ) :
    Integrable (fun ω => seq.ε i ω * seq.ε j ω) (↑P) :=
  Integrable.bdd_mul (seq.integrable j) (seq.integrable i).aestronglyMeasurable (seq.norm_le_one i)
end IndepRademacherSeq
end RademacherApprox
