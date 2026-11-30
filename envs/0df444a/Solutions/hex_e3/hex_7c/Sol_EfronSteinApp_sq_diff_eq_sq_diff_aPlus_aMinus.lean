-- Prove2me | solution 1 for EfronSteinApp.sq_diff_eq_sq_diff_aPlus_aMinus
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:45.54971+00:00
-- url     : https://prove2.me/submissions/a6d81086-a2c8-4bab-8a2b-1fcd6a4dd36d

import Definitions.hex_13.hex_cd.Def_SLT_GaussianPoincare_RademacherApprox
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Theorems.hex_f6.hex_78.Thm_EfronSteinApp_aPlus_aMinus_eps_pos
import Theorems.hex_bd.hex_91.Thm_EfronSteinApp_aPlus_aMinus_eps_neg

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal Topology
open EfronSteinApp
open RademacherApprox
variable {Ω : Type*} {n : ℕ}
namespace EfronSteinApp
theorem _root_.solution (f : ℝ → ℝ) (ε : ℕ → Ω → ℝ)
    (i : Fin n) (ω : Ω) (hε : ε i ω = 1 ∨ ε i ω = -1) :
    (f (rademacherSum ε n ω) - f (rademacherSumFlipped ε i ω))^2 =
    (f (aPlus ε i ω) - f (aMinus ε i ω))^2 := by
  rcases hε with h | h
  · -- Case εᵢ = 1
    obtain ⟨haplus, haminus⟩ := aPlus_aMinus_eps_pos ε i ω h
    have hflip : rademacherSumFlipped ε i ω = rademacherSum ε n ω - 2 / Real.sqrt n := by
      unfold rademacherSumFlipped
      simp only [h, mul_one]
    rw [haplus, haminus, hflip]
  · -- Case εᵢ = -1
    obtain ⟨haplus, haminus⟩ := aPlus_aMinus_eps_neg ε i ω h
    have hflip : rademacherSumFlipped ε i ω = rademacherSum ε n ω + 2 / Real.sqrt n := by
      unfold rademacherSumFlipped
      simp only [h, mul_neg_one, neg_div, sub_neg_eq_add]
    rw [haplus, haminus, hflip]
    ring_nf
end EfronSteinApp
