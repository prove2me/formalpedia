-- Prove2me | Theorems.hex_19.hex_fd.Thm_Erdos274_PrimeOrder_lt_pow_ordMod
-- name    : Erdos274.PrimeOrder.lt_pow_ordMod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:11:50.233629+00:00
-- url     : https://prove2.me/theorems/19fdc3c3-5525-486a-b567-46e501679eef
-- title:
--   Prime Order: lt pow ord Mod
-- statement:
--   `p < q^{ord_p q}`: the order of `q` is large enough that `q^{ord_p q} − 1`,
--   which `p` divides, is at least `p`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L153-L166
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/PrimeOrder.lean#L153-L166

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

theorem Erdos274.PrimeOrder.lt_pow_ordMod {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    p < q ^ ordMod p q := by sorry
