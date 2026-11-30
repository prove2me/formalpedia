-- Prove2me | solution 1 for Erdos274.PrimeOrder.piBelow_nineteen_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:09.357191+00:00
-- url     : https://prove2.me/submissions/ae5c6a16-24ac-4b38-bba5-85d43311f1d1

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_bf.hex_9d.Thm_Erdos274_PrimeOrder_piBelow_nineteen

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution : piBelow 19 ≤ 28 / 5 := by
  rw [piBelow_nineteen]; norm_num
end Erdos274.PrimeOrder
