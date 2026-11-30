-- Prove2me | Theorems.hex_00.hex_9a.Thm_Erdos274_PrimeOrder_sOrd_le_sum
-- name    : Erdos274.PrimeOrder.sOrd_le_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:28.32467+00:00
-- url     : https://prove2.me/theorems/009a112c-c245-41f9-97ae-038aa72136d0
-- title:
--   Prime Order: s Ord le sum
-- statement:
--   A lower bound on every order gives an upper bound on `S_p`.  Useful when
--   the exact orders are not worth carrying: only `k q ≤ ord_p q` is needed.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L121-L130
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L121-L130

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

theorem Erdos274.PrimeOrder.sOrd_le_sum {p : ℕ} (k : ℕ → ℕ) (hk : ∀ q ∈ p.primesBelow, k q ≤ ordMod p q) :
    sOrd p ≤ ∑ q ∈ p.primesBelow, ((q : ℚ) ^ k q)⁻¹ := by sorry
