-- Prove2me | Theorems.hex_45.hex_e0.Thm_Erdos274_PrimeOrder_two_le_ordMod
-- name    : Erdos274.PrimeOrder.two_le_ordMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:46.787188+00:00
-- url     : https://prove2.me/theorems/45e08784-2411-4a97-8d43-29286d9fe771
-- title:
--   Prime Order: two le ord Mod
-- statement:
--   `ord_p q ≥ 2` for a prime `q < p`: order one would mean `p ∣ q − 1`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L169-L177
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L169-L177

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

theorem Erdos274.PrimeOrder.two_le_ordMod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    2 ≤ ordMod p q := by sorry
