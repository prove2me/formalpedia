-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_thirtyone_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:27.393814+00:00
-- url     : https://prove2.me/submissions/91a4be28-a6bd-41d5-af52-0f718337f4d8

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_33.hex_b2.Thm_Erdos274_PrimeOrder_piBelow_thirtyone

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : piBelow 31 ≤ 317 / 50 := by
  rw [piBelow_thirtyone]; norm_num
end Erdos274.PrimeOrder
