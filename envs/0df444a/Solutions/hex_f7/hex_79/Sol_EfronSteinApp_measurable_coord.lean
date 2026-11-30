-- Prove2me | solution 1 for EfronSteinApp.measurable_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:50.381796+00:00
-- url     : https://prove2.me/submissions/34da5c88-78f1-48fc-b899-d3cd8e5ffbb1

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
namespace EfronSteinApp
theorem _root_.solution (i : Fin n) : Measurable (fun x : RademacherSpace n => x i) :=
  measurable_pi_apply i
end EfronSteinApp
