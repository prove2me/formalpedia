-- Prove2me | solution 1 for Erdos274.PrimeOrder.primesBelow_thirteen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:46.203145+00:00
-- url     : https://prove2.me/submissions/d1903dd5-450c-4305-accb-505e705bcad3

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
namespace Erdos274.PrimeOrder
theorem _root_.solution : Nat.primesBelow 13 = {2, 3, 5, 7, 11} := by decide
end Erdos274.PrimeOrder
