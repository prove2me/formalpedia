-- Prove2me | Theorems.hex_06.hex_2d.Thm_Erdos274_PrimeOrder_sOrd_le_card_div
-- name    : Erdos274.PrimeOrder.sOrd_le_card_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:14:31.025484+00:00
-- url     : https://prove2.me/theorems/062df3b8-ea2c-582c-9015-d7c658aef413
-- title:
--   Prime Order: s Ord le card div
-- statement:
--   **The uniform bound.**  Every term of `S_p` is at most `1/(p+1)`, so
--   `S_p ≤ π(p)/(p+1)` with no reference to any individual order.  See the section
--   comment for why this does not reach the primes below `37`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L182-L197
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L182-L197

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

theorem Erdos274.PrimeOrder.sOrd_le_card_div {p : ℕ} (hp : p.Prime) :
    sOrd p ≤ (p.primesBelow.card : ℚ) / ((p : ℚ) + 1) := by sorry
