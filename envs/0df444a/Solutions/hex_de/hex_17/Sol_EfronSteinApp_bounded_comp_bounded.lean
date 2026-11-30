-- Prove2me | solution 1 for EfronSteinApp.bounded_comp_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:11.513401+00:00
-- url     : https://prove2.me/submissions/83163a63-9b6a-41dd-845d-32caa5002390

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
variable {Ω : Type*}
namespace EfronSteinApp
theorem _root_.solution {f : ℝ → ℝ} {X : Ω → ℝ} {C : ℝ}
    (hbdd : ∀ x : ℝ, ‖f x‖ ≤ C) :
    ∀ ω : Ω, ‖f (X ω)‖ ≤ C := fun ω => hbdd (X ω)
end EfronSteinApp
