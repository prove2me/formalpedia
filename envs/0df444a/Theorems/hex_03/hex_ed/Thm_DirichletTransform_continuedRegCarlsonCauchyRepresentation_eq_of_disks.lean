-- Prove2me | Theorems.hex_03.hex_ed.Thm_DirichletTransform_continuedRegCarlsonCauchyRepresentation_eq_of_disks
-- name    : DirichletTransform.continuedRegCarlsonCauchyRepresentation_eq_of_disks
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:57:21.031125+00:00
-- url     : https://prove2.me/theorems/03ed9cff-c6c4-5ef2-bf41-cfb95e4b685c
-- title:
--   Dirichlet Transform: continued Reg Carlson Cauchy Representation eq of disks
-- statement:
--   Independence of the enclosing circle for all complex parameters. Both
--   circles must bound disks on which the same scalar function is holomorphic.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L130-L138
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/CauchyContinuation.lean#L130-L138

module
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuedRegCarlsonCauchyRepresentation_eq_of_disks (n : ℕ)
    {f : ℂ → ℂ} {z : ι → ℂ} {c d : ℂ} {R S : ℝ}
    (hR : 0 < R) (hS : 0 < S)
    (hfR : DiffContOnCl ℂ f (ball c R)) (hfS : DiffContOnCl ℂ f (ball d S))
    (hzR : Set.range z ⊆ ball c R) (hzS : Set.range z ⊆ ball d S) (b : ι → ℂ) :
    continuedRegCarlsonCauchyRepresentation n b z c R f =
      continuedRegCarlsonCauchyRepresentation n b z d S f := by sorry
