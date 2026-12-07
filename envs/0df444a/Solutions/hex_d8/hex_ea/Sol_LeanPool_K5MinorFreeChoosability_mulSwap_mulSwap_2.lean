-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.mulSwap_mulSwap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:53.322141+00:00
-- url     : https://prove2.me/submissions/3327ff74-320b-446b-b454-093f521ceaa6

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
