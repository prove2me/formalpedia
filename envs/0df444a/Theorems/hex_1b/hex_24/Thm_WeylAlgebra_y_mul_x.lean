-- Prove2me | Theorems.hex_1b.hex_24.Thm_WeylAlgebra_y_mul_x
-- name    : WeylAlgebra.y_mul_x
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:05.850654+00:00
-- url     : https://prove2.me/theorems/1b24d469-b0fc-5b08-af20-d4e838ca71a8
-- title:
--   Weyl Algebra: y mul x
-- statement:
--   `y j * x i = x i * y j - δ i j`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L89-L95
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L89-L95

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

theorem WeylAlgebra.y_mul_x [DecidableEq σ] (i j : σ) :
    y R j * x R i = x R i * y R j - if i = j then 1 else 0 := by sorry
