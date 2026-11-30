-- Prove2me | solution 1 for EfronSteinApp.aPlus_aMinus_eps_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:13:18.930945+00:00
-- url     : https://prove2.me/submissions/e96191c5-72ae-4178-9bd4-bb090872f23a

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
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) (h : ε i ω = 1) :
    aPlus ε i ω = rademacherSum ε n ω ∧
    aMinus ε i ω = rademacherSum ε n ω - 2 / Real.sqrt n := by
  unfold aPlus aMinus
  simp only [h, sub_self, zero_div, add_zero]
  constructor
  · trivial
  · norm_num
end EfronSteinApp
