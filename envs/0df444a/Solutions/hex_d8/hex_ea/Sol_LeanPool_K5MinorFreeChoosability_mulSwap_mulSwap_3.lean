-- Prove2me | solution 3 for LeanPool.K5MinorFreeChoosability.mulSwap_mulSwap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:10.652048+00:00
-- url     : https://prove2.me/submissions/5985b018-5270-43f5-ace0-479a7b926e91

module
public import Mathlib
public import Definitions.hex_35.hex_c4.Def_LeanPool_K5MinorFreeChoosability_Planar_Orbits
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {α : Type*}
variable [DecidableEq α]
theorem solution (π : Perm α) (x y : α) : π * swap x y * swap x y = π := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold swap; first | rfl | ring | abel | norm_num | simp_all | grind)
