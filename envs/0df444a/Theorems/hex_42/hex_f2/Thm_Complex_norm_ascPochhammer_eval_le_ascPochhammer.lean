-- Prove2me | Theorems.hex_42.hex_f2.Thm_Complex_norm_ascPochhammer_eval_le_ascPochhammer
-- name    : Complex.norm_ascPochhammer_eval_le_ascPochhammer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:04:38.295583+00:00
-- url     : https://prove2.me/theorems/42f22b3a-20ff-48d8-8c52-23782847f4e0
-- title:
--   Complex: norm asc Pochhammer eval le asc Pochhammer
-- statement:
--   The sharp elementary Pochhammer bound, retaining the rising factorial rather
--   than replacing every factor by the largest one.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Estimates.lean#L22-L32
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/Estimates.lean#L22-L32

module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_6a.hex_9e.Def_Pochhammer_Estimates
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex

theorem Complex.norm_ascPochhammer_eval_le_ascPochhammer (a : ℂ) (n : ℕ) {B : ℝ}
    (ha : ‖a‖ ≤ B) :
    ‖(ascPochhammer ℂ n).eval a‖ ≤ (ascPochhammer ℝ n).eval B := by sorry
