-- Prove2me | Theorems.hex_3c.hex_1e.Thm_WeylAlgebra_of_inl_mul_of_inr_self
-- name    : WeylAlgebra.of_inl_mul_of_inr_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:26.664395+00:00
-- url     : https://prove2.me/theorems/3c1e6359-bcae-4f66-8014-a600d8690424
-- title:
--   Weyl Algebra: of inl mul of inr self
-- statement:
--   The defining commutation relation: `x i * y i = y i * x i + 1`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L141-L144
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L141-L144

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}

theorem WeylAlgebra.of_inl_mul_of_inr_self (i : σ) :
    of R (Sum.inl i) * of R (Sum.inr i) = of R (Sum.inr i) * of R (Sum.inl i) + 1 := by sorry
