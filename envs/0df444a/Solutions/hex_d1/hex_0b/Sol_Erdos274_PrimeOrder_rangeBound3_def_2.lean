-- Prove2me | solution 2 for Erdos274.PrimeOrder.rangeBound3_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:54:12.232797+00:00
-- url     : https://prove2.me/submissions/37aa35e6-08eb-4956-b90b-456c1bec9215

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
theorem solution (a b : ℕ) :
    rangeBound3 a b = ∑ q ∈ b.primesBelow, min (((q : ℚ) ^ 3)⁻¹) (((a : ℚ) + 1)⁻¹) := by 
  rfl
