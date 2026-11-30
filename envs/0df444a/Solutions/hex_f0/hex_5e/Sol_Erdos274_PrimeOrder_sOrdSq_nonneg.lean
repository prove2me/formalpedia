-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrdSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:18.978464+00:00
-- url     : https://prove2.me/submissions/fcd54965-b230-4c9f-a149-9a96122ecb46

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
theorem _root_.solution (p : ℕ) : 0 ≤ sOrdSq p :=
  Finset.sum_nonneg fun q _ ↦ inv_nonneg.mpr (by positivity)
end Erdos274.PrimeOrder
