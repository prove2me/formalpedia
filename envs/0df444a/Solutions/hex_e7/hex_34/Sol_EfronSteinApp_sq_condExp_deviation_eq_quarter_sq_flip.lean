-- Prove2me | solution 1 for EfronSteinApp.sq_condExp_deviation_eq_quarter_sq_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:48.259762+00:00
-- url     : https://prove2.me/submissions/9ff09fe1-5c2c-4a81-a270-56780a8abfb1

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_90.hex_38.Thm_EfronSteinApp_sq_diff_condExp_eq_quarter_sq_diff
import Theorems.hex_ad.hex_d4.Thm_EfronSteinApp_sq_diff_flipped_eq_sq_ZPlus_ZMinus

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ) (i : Fin n)
    (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - (ZPlus f ε i ω + ZMinus f ε i ω) / 2)^2 =
    (1/4) * (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 := by
  rw [sq_diff_condExp_eq_quarter_sq_diff f ε i ω hε,
      sq_diff_flipped_eq_sq_ZPlus_ZMinus f ε i ω hε]
end EfronSteinApp
