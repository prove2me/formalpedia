-- Prove2me | Theorems.hex_02.hex_69.Thm_WeylAlgebra_rep_y_apply
-- name    : WeylAlgebra.rep_y_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:24.533903+00:00
-- url     : https://prove2.me/theorems/02698836-9c18-4bf0-a8c3-2924eb859ee6
-- title:
--   Weyl Algebra: rep y apply
-- statement:
--   The Weyl Algebra construction uses the rep y apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L227-L228
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L227-L228

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}

theorem WeylAlgebra.rep_y_apply (i : σ) (p : MvPolynomial σ R) : rep R σ (y R i) p = -pderiv i p := by sorry
