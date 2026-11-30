-- Prove2me | solution 1 for EfronSteinApp.aestronglyMeasurable_rademacherSumProd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:22:20.834409+00:00
-- url     : https://prove2.me/submissions/ca732a03-e95f-4cdd-8a2a-6382ff1d87df

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)
namespace EfronSteinApp
theorem _root_.solution :
    AEStronglyMeasurable (rademacherSumProd n) (rademacherProductMeasure n) :=
  (measurable_rademacherSumProd n).aestronglyMeasurable
end EfronSteinApp
