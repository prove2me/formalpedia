-- Prove2me | Theorems.hex_26.hex_fb.Thm_UnitaryProducts_Corrector_norm_pow_sub_pow_le
-- name    : UnitaryProducts.Corrector.norm_pow_sub_pow_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:05:28.69183+00:00
-- url     : https://prove2.me/theorems/26fb8f4f-850d-52da-83f0-0ec79ef76eee
-- title:
--   Corrector: norm pow sub pow le
-- statement:
--   Bound the full noncommutative telescope term by term, then sum its
--   scalar geometric majorant. This is the finite-sum argument of the product comparison bound.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L87-L106
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Simulation.lean#L87-L106

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormOneClass A]

theorem UnitaryProducts.Corrector.norm_pow_sub_pow_le {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * r ^ (n - 1) * ‖a - b‖ := by sorry
