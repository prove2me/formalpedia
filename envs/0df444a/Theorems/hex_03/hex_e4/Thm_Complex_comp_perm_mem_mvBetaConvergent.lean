-- Prove2me | Theorems.hex_03.hex_e4.Thm_Complex_comp_perm_mem_mvBetaConvergent
-- name    : Complex.comp_perm_mem_mvBetaConvergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:10:15.325225+00:00
-- url     : https://prove2.me/theorems/03e44e24-4506-4b85-a195-c55aeb6bc720
-- title:
--   Complex: comp perm mem mv Beta Convergent
-- statement:
--   Simultaneously permuting the parameters preserves the convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L66-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Beta/Complex/Basic.lean#L66-L69

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_46.hex_29.Def_Dirichlet_Beta_Complex_Basic
set_option autoImplicit true
@[expose] public section
open Fintype
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem Complex.comp_perm_mem_mvBetaConvergent {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent)
    (σ : Equiv.Perm ι) : b ∘ σ ∈ mvBetaConvergent := by sorry
