-- Prove2me | Theorems.hex_23.hex_53.Thm_Erdos274_divisors_inter_divisors
-- name    : Erdos274.divisors_inter_divisors
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:56.522098+00:00
-- url     : https://prove2.me/theorems/235314b7-6a8a-4d0c-bf77-5f4706ac69da
-- title:
--   Erdos274: divisors inter divisors
-- statement:
--   Two divisor sets intersect in the divisors of the gcd.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L129-L134
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L129-L134

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisors_inter_divisors {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.divisors ∩ b.divisors = (Nat.gcd a b).divisors := by sorry
