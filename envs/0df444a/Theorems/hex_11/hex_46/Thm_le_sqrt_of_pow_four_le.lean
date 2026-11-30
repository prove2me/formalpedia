-- Prove2me | Theorems.hex_11.hex_46.Thm_le_sqrt_of_pow_four_le
-- name    : le_sqrt_of_pow_four_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:26.145241+00:00
-- url     : https://prove2.me/theorems/1146fead-c07e-506d-b6ec-f549f417673e
-- title:
--   le sqrt of pow four le: le sqrt of pow four le
-- statement:
--   The le sqrt of pow four le construction uses the le sqrt of pow four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3066-L3074
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3066-L3074

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem le_sqrt_of_pow_four_le {a c : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ a ^ 2 * c) :
    a ≤ Real.sqrt c := by sorry
