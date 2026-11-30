-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.eulerDefect_removeFromCycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:36.178133+00:00
-- url     : https://prove2.me/submissions/474cb3a6-3596-4d63-a4c5-a820e8541a46

module
public import Definitions.hex_35.hex_c4.Def_LeanPool_K5MinorFreeChoosability_Planar_Orbits
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Theorems.hex_de.hex_2e.Thm_LeanPool_K5MinorFreeChoosability_eulerDefect_mul_swap_left
public import Theorems.hex_ff.hex_65.Thm_LeanPool_K5MinorFreeChoosability_removeFromCycle_eq_of_fixed
public import Theorems.hex_7a.hex_fb.Thm_LeanPool_K5MinorFreeChoosability_sameCycle_inv_apply_self


set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {D : Type*}
variable [DecidableEq D]
variable [Finite D]
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution (σ α : Perm D) (z : D) :
    eulerDefect (removeFromCycle σ z) α ≤ eulerDefect σ α := by
  by_cases hz : σ⁻¹ z = z
  · rw [removeFromCycle_eq_of_fixed hz]
  · exact eulerDefect_mul_swap_left hz (sameCycle_inv_apply_self σ z)
end LeanPool.K5MinorFreeChoosability
