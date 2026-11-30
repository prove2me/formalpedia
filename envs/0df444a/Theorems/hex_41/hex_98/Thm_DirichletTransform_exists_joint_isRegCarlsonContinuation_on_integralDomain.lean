-- Prove2me | Theorems.hex_41.hex_98.Thm_DirichletTransform_exists_joint_isRegCarlsonContinuation_on_integralDomain
-- name    : DirichletTransform.exists_joint_isRegCarlsonContinuation_on_integralDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:22:08.551716+00:00
-- url     : https://prove2.me/theorems/41980c0e-caba-5ae2-bb7c-00810a4ac05c
-- title:
--   Dirichlet Transform: exists joint is Reg Carlson Continuation on integral Domain
-- statement:
--   Joint entire-parameter continuation over the native node domain of any open
--   holomorphy domain. Convexity of that scalar domain is not required.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L92-L118
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/IntegralDomain.lean#L92-L118

module
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.exists_joint_isRegCarlsonContinuation_on_integralDomain
    {D : Set ℂ} (hDo : IsOpen D) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) :
    ∃ G : ((ι → ℂ) × (ι → ℂ)) → ℂ,
      AnalyticOnNhd ℂ G (univ ×ˢ carlsonIntegralNodeDomain D) ∧
      ∀ z ∈ carlsonIntegralNodeDomain D,
        IsRegCarlsonContinuation f z (fun b => G (b, z)) := by sorry
