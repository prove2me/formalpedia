-- Prove2me | Theorems.hex_2f.hex_d7.Thm_diagSum_smul
-- name    : diagSum_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:42:34.17568+00:00
-- url     : https://prove2.me/theorems/2fd787a6-e247-5e33-9929-b7796a473ff5
-- title:
--   diag Sum smul: diag Sum smul
-- statement:
--   The diag Sum smul construction uses the diag Sum smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L271-L278
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L271-L278

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexOrder
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem diagSum_smul (c : ℝ) (hc : 0 ≤ c) (A : E →L[ℂ] E) {n : ℕ} (v : Fin n → E) :
    diagSum ((c : ℂ) • A) v = ENNReal.ofReal c * diagSum A v := by sorry
