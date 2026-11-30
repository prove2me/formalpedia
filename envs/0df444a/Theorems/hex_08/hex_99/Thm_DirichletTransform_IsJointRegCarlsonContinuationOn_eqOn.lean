-- Prove2me | Theorems.hex_08.hex_99.Thm_DirichletTransform_IsJointRegCarlsonContinuationOn_eqOn
-- name    : DirichletTransform.IsJointRegCarlsonContinuationOn.eqOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:19:28.206593+00:00
-- url     : https://prove2.me/theorems/08998b7e-5163-5fab-b1a9-b80e00d5da73
-- title:
--   Is Joint Reg Carlson Continuation On: eq On
-- statement:
--   Uniqueness on a connected open scalar domain. Agreement is first obtained
--   on a full neighborhood of a diagonal tuple, not just on the diagonal itself.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L81-L106
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/HolomorphicDomain.lean#L81-L106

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

theorem DirichletTransform.IsJointRegCarlsonContinuationOn.eqOn
    {D : Set ℂ} (hDo : IsOpen D) (hDc : IsConnected D)
    {f : ℂ → ℂ} {G H : ((ι → ℂ) × (ι → ℂ)) → ℂ}
    (hG : IsJointRegCarlsonContinuationOn D f G)
    (hH : IsJointRegCarlsonContinuationOn D f H) :
    Set.EqOn G H {p | Set.range p.2 ⊆ D} := by sorry
