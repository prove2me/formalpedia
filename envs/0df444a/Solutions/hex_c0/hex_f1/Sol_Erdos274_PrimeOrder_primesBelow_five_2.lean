-- Prove2me | solution 2 for Erdos274.PrimeOrder.primesBelow_five
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:52.024228+00:00
-- url     : https://prove2.me/submissions/06c73ec3-22fa-4708-ab4a-51a0e9b94830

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
theorem solution : Nat.primesBelow 5 = {2, 3} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
