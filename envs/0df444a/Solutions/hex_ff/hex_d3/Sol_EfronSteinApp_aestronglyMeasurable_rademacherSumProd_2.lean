-- Prove2me | solution 2 for EfronSteinApp.aestronglyMeasurable_rademacherSumProd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:18.591436+00:00
-- url     : https://prove2.me/submissions/81bad9cd-757d-4d5f-ad86-a9e41e60d437

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable (n : ℕ)
theorem solution :
    AEStronglyMeasurable (rademacherSumProd n) (rademacherProductMeasure n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold AEStronglyMeasurable; try unfold rademacherSumProd; try unfold rademacherProductMeasure; first | fun_prop | continuity | measurability | simp_all | aesop)
