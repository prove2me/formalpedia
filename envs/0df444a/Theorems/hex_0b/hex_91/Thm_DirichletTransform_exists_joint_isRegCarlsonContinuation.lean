-- Prove2me | Theorems.hex_0b.hex_91.Thm_DirichletTransform_exists_joint_isRegCarlsonContinuation
-- name    : DirichletTransform.exists_joint_isRegCarlsonContinuation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:56:10.945746+00:00
-- url     : https://prove2.me/theorems/0b918e15-1957-41e4-a379-9d407b326e8f
-- title:
--   Dirichlet Transform: exists joint is Reg Carlson Continuation
-- statement:
--   **Carlson 6.3-6, continuation assertion for `n = 0`.** A regularized Dirichlet
--   average has a continuation jointly holomorphic on `ℂ^ι × Ω^ι`, where `Ω` is any convex
--   open set on which the averaged scalar function is holomorphic.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L30-L60
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/JointContinuation.lean#L30-L60

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_joint_isRegCarlsonContinuation
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      AnalyticOnNhd ℂ G {p | Set.range p.2 ⊆ Ω} ∧
      ∀ z, Set.range z ⊆ Ω → IsRegCarlsonContinuation f z (fun b => G (b, z)) := by sorry
