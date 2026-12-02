-- Prove2me | Theorems.hex_42.hex_a5.Thm_UnitaryProducts_Corrector_summable_norm_phiSeries_term
-- name    : UnitaryProducts.Corrector.summable_norm_phiSeries_term
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:07:54.686045+00:00
-- url     : https://prove2.me/theorems/42a5dc1d-2a1d-5027-bcac-41b5bdf06e61
-- title:
--   Corrector: summable norm phi Series term
-- statement:
--   The exponential averaging series converges absolutely in every normed algebra.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ExponentialAverage.lean#L36-L42
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/ExponentialAverage.lean#L36-L42

module
public import Mathlib
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [CompleteSpace A]

theorem UnitaryProducts.Corrector.summable_norm_phiSeries_term (a : A) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial (n + 1) : ℂ)⁻¹) • a ^ n‖) := by sorry
