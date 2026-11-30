-- Prove2me | Theorems.hex_3f.hex_92.Thm_EfronSteinApp_rademacherSumFlipped_eq
-- name    : EfronSteinApp.rademacherSumFlipped_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:13:22.66245+00:00
-- url     : https://prove2.me/theorems/3f92e998-1671-54e5-a95d-616092d0c975
-- title:
--   Efron Stein App: rademacher Sum Flipped eq
-- statement:
--   S_n^{(i)} equals S_n with εᵢ replaced by -εᵢ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L150-L164
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L150-L164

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

theorem EfronSteinApp.rademacherSumFlipped_eq (ε : ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) :
    rademacherSumFlipped ε i ω =
    (√n)⁻¹ * (∑ j : Fin n, if j = i then -ε i ω else ε j ω) := by sorry
