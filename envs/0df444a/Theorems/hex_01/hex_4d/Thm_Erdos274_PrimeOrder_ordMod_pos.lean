-- Prove2me | Theorems.hex_01.hex_4d.Thm_Erdos274_PrimeOrder_ordMod_pos
-- name    : Erdos274.PrimeOrder.ordMod_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:56:38.300039+00:00
-- url     : https://prove2.me/theorems/014d7eac-44b5-5ae3-831a-682dd51a240b
-- title:
--   Prime Order: ord Mod pos
-- statement:
--   `ord_p q > 0` whenever `q` is a unit mod the prime `p`: its order divides
--   `p − 1 ≠ 0` by Fermat.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L94-L104
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L94-L104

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

theorem Erdos274.PrimeOrder.ordMod_pos {p q : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q) : 0 < ordMod p q := by sorry
