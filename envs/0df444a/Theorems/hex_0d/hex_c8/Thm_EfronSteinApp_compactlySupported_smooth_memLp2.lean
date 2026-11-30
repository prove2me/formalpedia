-- Prove2me | Theorems.hex_0d.hex_c8.Thm_EfronSteinApp_compactlySupported_smooth_memLp2
-- name    : EfronSteinApp.compactlySupported_smooth_memLp2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:00:23.453481+00:00
-- url     : https://prove2.me/theorems/0dc8a0dc-cb0a-54c0-b5b3-6342ec4051a7
-- title:
--   Efron Stein App: compactly Supported smooth mem Lp2
-- statement:
--   The composition is in MemLp 2.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L124-L132
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianPoincare/EfronSteinApp.lean#L124-L132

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
variable [MeasurableSpace Ω]

theorem EfronSteinApp.compactlySupported_smooth_memLp2 {f : ℝ → ℝ}
    (hf : CompactlySupportedSmooth f)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X P) :
    MemLp (fun ω => f (X ω)) 2 P := by sorry
