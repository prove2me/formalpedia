-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:45:18.636567+00:00
-- url     : https://prove2.me/submissions/ac724d34-f1ad-4c5f-b5d7-4b4a28bf002c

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
theorem _root_.solution (p : ℕ) : 0 ≤ sOrd p :=
  Finset.sum_nonneg fun q _ ↦ inv_nonneg.mpr (by positivity)
end Erdos274.PrimeOrder
