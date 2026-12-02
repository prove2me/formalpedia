-- Prove2me | Theorems.hex_3c.hex_fe.Thm_UnitaryProducts_Paper_exists_isHermitian_evol_eq_of_unitary
-- name    : UnitaryProducts.Paper.exists_isHermitian_evol_eq_of_unitary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:55.765413+00:00
-- url     : https://prove2.me/theorems/3cfe9101-a34a-5b6f-ab02-d24a2d841862
-- title:
--   Paper: exists is Hermitian evol eq of unitary
-- statement:
--   Every unitary matrix is $e^{-iA}$ for a Hermitian $A$: its spectrum is finite, so it misses a
--   point $e^{i\beta}$ of the circle, and it lies in a closed arc of half-width $r < \pi$ about
--   $-e^{i\beta}$. Used by `unitary_product_evolution`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L276-L320
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L276-L320

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.exists_isHermitian_evol_eq_of_unitary {U : 𝕄} (hU : star U * U = 1) :
    ∃ A : 𝕄, A.IsHermitian ∧ UnitaryProducts.evol A 1 = U := by sorry
