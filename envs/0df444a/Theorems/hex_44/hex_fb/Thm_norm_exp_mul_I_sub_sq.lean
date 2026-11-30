-- Prove2me | Theorems.hex_44.hex_fb.Thm_norm_exp_mul_I_sub_sq
-- name    : norm_exp_mul_I_sub_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:59:13.703437+00:00
-- url     : https://prove2.me/theorems/44fbc977-488e-5e0d-a44b-4d83c1623b6d
-- title:
--   norm exp mul I sub sq: norm exp mul I sub sq
-- statement:
--   The norm exp mul I sub sq construction uses the norm exp mul I sub sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5494-L5500
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5494-L5500

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem norm_exp_mul_I_sub_sq (a b : ℝ) :
    ‖exp (a * I) - exp (b * I)‖ ^ 2 = 2 - 2 * Real.cos (a - b) := by sorry
