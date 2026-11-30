-- Prove2me | solution 1 for Erdos274.PrimeOrder.rangeBound3_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:51:05.147206+00:00
-- url     : https://prove2.me/submissions/60f3206b-6e17-4e40-8048-77a8e61acee4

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
theorem _root_.solution (a b : ℕ) :
    rangeBound3 a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 3)⁻¹) (((a : ℚ) + 1)⁻¹) :=
  rfl
end Erdos274.PrimeOrder
