-- Prove2me | Theorems.hex_0c.hex_df.Thm_Erdos274_divisorMass_insert_add_image_gcd
-- name    : Erdos274.divisorMass_insert_add_image_gcd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:42.575552+00:00
-- url     : https://prove2.me/theorems/0cdfd369-e3bc-5169-a2e7-e0160f8bb3a9
-- title:
--   Erdos274: divisor Mass insert add image gcd
-- statement:
--   Inserting a size `m` adds mass `m` and double-counts exactly the mass of
--   the gcds with the existing sizes: `μ(insert m R) + μ(gcd m '' R) = m + μ(R)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L164-L176
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/Arithmetic/DivisorMass.lean#L164-L176

module
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Order.Star.Basic
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset

theorem Erdos274.divisorMass_insert_add_image_gcd {m : ℕ} (hm : m ≠ 0)
    {R : Finset ℕ} (hR : ∀ r ∈ R, r ≠ 0) :
    divisorMass (insert m R) + divisorMass (R.image (Nat.gcd m)) =
      m + divisorMass R := by sorry
