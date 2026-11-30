-- Prove2me | solution 1 for Erdos274.PrimeOrder.sOrd_le_rangeBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:38.231476+00:00
-- url     : https://prove2.me/submissions/6ac312bb-5de0-4121-88f5-34124e1b53ff

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_68.hex_2e.Thm_Erdos274_PrimeOrder_sOrd_le_rangeBound_self
public import Theorems.hex_4b.hex_12.Thm_Erdos274_PrimeOrder_rangeBound_mono

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {a b p : ℕ} (hp : p.Prime) (hap : a ≤ p) (hpb : p ≤ b) :
    sOrd p ≤ rangeBound a b :=
  (sOrd_le_rangeBound_self hp).trans (rangeBound_mono hap hpb)
end Erdos274.PrimeOrder
