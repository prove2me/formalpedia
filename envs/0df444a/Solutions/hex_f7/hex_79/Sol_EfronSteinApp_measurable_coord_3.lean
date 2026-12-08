-- Prove2me | solution 3 for EfronSteinApp.measurable_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:52.77219+00:00
-- url     : https://prove2.me/submissions/3387adf2-5bf7-446d-8108-a64d3b72499e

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
theorem solution (i : Fin n) : Measurable (fun x : RademacherSpace n => x i) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold RademacherSpace; first | fun_prop | continuity | measurability | simp_all | aesop)
