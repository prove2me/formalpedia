-- Prove2me | Theorems.hex_16.hex_9b.Thm_P2M_WeylAlgebra_eq___of_commute_92213b7844a8
-- name    : P2M_WeylAlgebra_eq___of_commute_92213b7844a8
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:04.40158+00:00
-- url     : https://prove2.me/theorems/169b5f11-6ebb-5f47-94ce-e1ad9a9f54f8
-- title:
--   P2 M Weyl Algebra eq   of commute 92213b7844a8: P2 M Weyl Algebra eq   of commute 92213b7844a8
-- statement:
--   An element commuting with every position generator is a polynomial in the positions.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L203-L219
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L203-L219

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]

theorem P2M_WeylAlgebra_eq___of_commute_92213b7844a8 (z : WeylAlgebra R σ) (h : ∀ j, Commute z (x R j)) :
    z = ι R σ (rep R σ z 1) := by sorry

alias «WeylAlgebra».«eq_ι_of_commute» := P2M_WeylAlgebra_eq___of_commute_92213b7844a8
