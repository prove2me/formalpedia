-- Prove2me | Theorems.hex_3d.hex_ff.Thm_ascPochhammer_eval_split_reflect
-- name    : ascPochhammer_eval_split_reflect
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:07.011328+00:00
-- url     : https://prove2.me/theorems/3dff89c1-14ca-5151-a948-f8a1f365b43d
-- title:
--   asc Pochhammer eval split reflect: asc Pochhammer eval split reflect
-- statement:
--   Splitting an ascending Pochhammer symbol and reflecting the remaining factors.
--
--   The multiplicative form remains valid when one of the Pochhammer factors vanishes, unlike the
--   corresponding quotient identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L52-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Identities.lean#L52-L71

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
set_option autoImplicit true
@[expose] public section
open Polynomial
public section
noncomputable section

theorem ascPochhammer_eval_split_reflect {R : Type*} [CommRing R] (c : R) {m n : ℕ} (hmn : m ≤ n) :
    (ascPochhammer R n).eval c =
      (-1 : R) ^ (n - m) * (ascPochhammer R m).eval c *
        (ascPochhammer R (n - m)).eval (1 - c - n) := by sorry
