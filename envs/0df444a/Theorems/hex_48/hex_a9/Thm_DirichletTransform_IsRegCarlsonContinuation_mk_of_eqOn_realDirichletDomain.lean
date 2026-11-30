-- Prove2me | Theorems.hex_48.hex_a9.Thm_DirichletTransform_IsRegCarlsonContinuation_mk_of_eqOn_realDirichletDomain
-- name    : DirichletTransform.IsRegCarlsonContinuation.mk_of_eqOn_realDirichletDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:46:38.866673+00:00
-- url     : https://prove2.me/theorems/48a9dd3c-55b6-5b79-b803-33d35cbc625c
-- title:
--   Is Reg Carlson Continuation: mk of eq On real Dirichlet Domain
-- statement:
--   An entire candidate can be recognized as a Carlson continuation by comparison on positive
--   real parameters with any already established continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L106-L114
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L106-L114

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonContinuation.mk_of_eqOn_realDirichletDomain
    {f : ℂ → ℂ} {z : ι → ℂ} {G H : (ι → ℂ) → ℂ}
    (hG : AnalyticOnNhd ℂ G Set.univ) (hH : IsRegCarlsonContinuation f z H)
    (hEq : ∀ b : ι → ℝ, b ∈ mvRealBetaDomain →
      G (fun i ↦ (b i : ℂ)) = H (fun i ↦ (b i : ℂ))) :
    IsRegCarlsonContinuation f z G := by sorry
