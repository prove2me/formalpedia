-- Prove2me | Theorems.hex_39.hex_90.Thm_Erdos274_divisorClosure_image
-- name    : Erdos274.divisorClosure_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:39.60752+00:00
-- url     : https://prove2.me/theorems/399097e1-34a2-57f9-9663-21ec91390684
-- title:
--   Erdos274: divisor Closure image
-- statement:
--   The divisor closure of an image of a finset.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L137-L141
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L137-L141

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorClosure_image {α : Type*} (s : Finset α) (f : α → ℕ) :
    divisorClosure (s.image f) = s.biUnion fun j ↦ (f j).divisors := by sorry
