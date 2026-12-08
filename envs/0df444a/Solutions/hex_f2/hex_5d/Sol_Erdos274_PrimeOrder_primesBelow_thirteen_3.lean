-- Prove2me | solution 3 for Erdos274.PrimeOrder.primesBelow_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:45:55.299913+00:00
-- url     : https://prove2.me/submissions/b3f5cff9-1da2-4cbc-9061-8f24b698ffca

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
theorem solution : Nat.primesBelow 13 = {2, 3, 5, 7, 11} := by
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
  | (try unfold Nat.primesBelow; first | rfl | ring | abel | norm_num | simp_all | grind)
