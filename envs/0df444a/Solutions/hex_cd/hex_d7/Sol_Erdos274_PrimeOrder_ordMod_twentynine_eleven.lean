-- Prove2me | solution 1 for Erdos274.PrimeOrder.ordMod_twentynine_eleven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:23.517796+00:00
-- url     : https://prove2.me/submissions/2f2b2fd4-d159-42e5-a980-b69a39195988

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_de.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_eq_of

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : ordMod 29 11 = 28 :=
  ordMod_eq_of (by norm_num) (by decide) (by decide)
end Erdos274.PrimeOrder
