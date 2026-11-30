-- Prove2me | solution 1 for Erdos274.PrimeOrder.ordMod_pos_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:28.682835+00:00
-- url     : https://prove2.me/submissions/948cd23d-71cc-430a-a241-8fd5a07470fc

module
public import Definitions.hex_0b.hex_e7.Def_Erdos274_Arithmetic_Efficiency
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.FieldTheory.Finite.Basic
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Theorems.hex_01.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_pos

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.PrimeOrder
open Finset
namespace Erdos274.PrimeOrder
theorem _root_.solution {p q : ℕ} (hp : p.Prime) (hq : q ∈ p.primesBelow) :
    0 < ordMod p q := by
  refine ordMod_pos hp fun hdvd ↦ ?_
  have hqp : q < p := Nat.lt_of_mem_primesBelow hq
  have hq0 : 0 < q := (Nat.prime_of_mem_primesBelow hq).pos
  have := Nat.le_of_dvd hq0 hdvd
  omega
end Erdos274.PrimeOrder
