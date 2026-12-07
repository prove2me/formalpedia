-- Prove2me | solution 2 for EfronSteinApp.measurable_coord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:17.310353+00:00
-- url     : https://prove2.me/submissions/4897097b-d24a-4d93-89f2-cebe497c0b43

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
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
