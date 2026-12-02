-- Prove2me | Theorems.hex_45.hex_9e.Thm_UnitaryProducts_Corrector_norm_cubicPowDerivative_le
-- name    : UnitaryProducts.Corrector.norm_cubicPowDerivative_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:09:19.1486+00:00
-- url     : https://prove2.me/theorems/459ecd57-f87d-599f-a4dc-986fa5c098eb
-- title:
--   Corrector: norm cubic Pow Derivative le
-- statement:
--   $\|\partial(a^n)[b]\| \le n r^{n-1}\|b\|$ for $\|a\| \le r$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerDerivative.lean#L23-L40
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/PowerDerivative.lean#L23-L40

module
public import Mathlib
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
omit [NormedAlgebra ℂ A] [CompleteSpace A]

theorem UnitaryProducts.Corrector.norm_cubicPowDerivative_le {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (n : ℕ) :
    ‖cubicPowDerivative a b n‖ ≤ n * r ^ (n - 1) * ‖b‖ := by sorry
