-- Prove2me | Theorems.hex_14.hex_ca.Thm_WeylAlgebra_y_mul_nf_mem
-- name    : WeylAlgebra.y_mul_nf_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:15.025247+00:00
-- url     : https://prove2.me/theorems/14ca14d7-a42c-53cf-b5da-f5ce2a72b093
-- title:
--   Weyl Algebra: y mul nf mem
-- statement:
--   The Weyl Algebra construction uses the y mul nf mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L67-L76
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L67-L76

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.y_mul_nf_mem (j : σ) (P : MvPolynomial σ (MvPolynomial σ R)) :
    y R j * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by sorry
