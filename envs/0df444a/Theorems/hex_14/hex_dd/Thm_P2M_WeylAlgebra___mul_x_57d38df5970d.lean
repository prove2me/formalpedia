-- Prove2me | Theorems.hex_14.hex_dd.Thm_P2M_WeylAlgebra___mul_x_57d38df5970d
-- name    : P2M_WeylAlgebra___mul_x_57d38df5970d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:50.316445+00:00
-- url     : https://prove2.me/theorems/14dd8ed9-8ac8-5cc2-90b6-a9a602be2499
-- title:
--   P2 M Weyl Algebra   mul x 57d38df5970d: P2 M Weyl Algebra   mul x 57d38df5970d
-- statement:
--   Moving a position generator to the left past a polynomial in the momenta:
--   `η q * x i = x i * η q - η (∂_i q)`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L152-L174
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L152-L174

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

theorem P2M_WeylAlgebra___mul_x_57d38df5970d (i : σ) (q : MvPolynomial σ R) :
    η R σ q * x R i = x R i * η R σ q - η R σ (pderiv i q) := by sorry

alias «WeylAlgebra».«η_mul_x» := P2M_WeylAlgebra___mul_x_57d38df5970d
