-- Prove2me | Theorems.hex_1c.hex_81.Thm_Complex_ascPochhammer_eval_split_reflection
-- name    : Complex.ascPochhammer_eval_split_reflection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:55.487963+00:00
-- url     : https://prove2.me/theorems/1c810d3d-e822-4ac1-8e95-f2c6c8f7651a
-- title:
--   Complex: asc Pochhammer eval split reflection
-- statement:
--   Splitting an ascending Pochhammer symbol and reflecting the remaining factors.
--
--   The multiplicative form remains valid when one of the Pochhammer factors vanishes, unlike the
--   corresponding quotient identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L67-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Gamma.lean#L67-L71

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
set_option autoImplicit true
@[expose] public section
open Finset Polynomial
public section
noncomputable section
open Complex

theorem Complex.ascPochhammer_eval_split_reflection (c : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    (ascPochhammer ℂ n).eval c =
      (-1 : ℂ) ^ (n - m) * (ascPochhammer ℂ m).eval c *
        (ascPochhammer ℂ (n - m)).eval (1 - c - n) := by sorry
