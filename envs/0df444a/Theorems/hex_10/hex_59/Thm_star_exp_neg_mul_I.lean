-- Prove2me | Theorems.hex_10.hex_59.Thm_star_exp_neg_mul_I
-- name    : star_exp_neg_mul_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:59.046368+00:00
-- url     : https://prove2.me/theorems/10592a79-8fa0-51ba-b052-5536d4970efc
-- title:
--   star exp neg mul I: star exp neg mul I
-- statement:
--   The star exp neg mul I construction uses the star exp neg mul I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4815-L4818
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4815-L4818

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

theorem star_exp_neg_mul_I (β : ℝ) : star (exp (-(β * I))) * exp (-(β * I)) = 1 := by sorry
