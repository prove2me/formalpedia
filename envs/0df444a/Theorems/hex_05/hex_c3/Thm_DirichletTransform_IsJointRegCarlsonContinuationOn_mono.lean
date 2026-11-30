-- Prove2me | Theorems.hex_05.hex_c3.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_mono
-- name    : DirichletTransform.IsJointRegCarlsonContinuationOn.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:57.946597+00:00
-- url     : https://prove2.me/theorems/05c36b9d-aaf0-58a0-96f9-ed44ad024e92
-- title:
--   Is Joint Reg Carlson Continuation On: mono
-- statement:
--   Restricting the scalar domain preserves a joint continuation.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L59-L63
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L59-L63

module
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_66.hex_33.Def_Dirichlet_Average_HolomorphicDomain
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsJointRegCarlsonContinuationOn.mono
    {D V : Set ℂ} {f : ℂ → ℂ} {G : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G) (hVD : V ⊆ D) :
    IsJointRegCarlsonContinuationOn V f G := by sorry
