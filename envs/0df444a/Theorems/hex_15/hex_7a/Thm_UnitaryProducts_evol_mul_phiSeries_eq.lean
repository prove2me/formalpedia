-- Prove2me | Theorems.hex_15.hex_7a.Thm_UnitaryProducts_evol_mul_phiSeries_eq
-- name    : UnitaryProducts.evol_mul_phiSeries_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:17:56.981803+00:00
-- url     : https://prove2.me/theorems/157a1251-668a-5e7c-be25-ac9299686928
-- title:
--   Unitary Products: evol mul phi Series eq
-- statement:
--   The averaging operator as a Duhamel integral:
--   `e^{-iB} Φ_B(E) = ∫₀¹ e^{-i(1-u)B} E e^{-iuB} du`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L84-L96
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L84-L96

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.evol_mul_phiSeries_eq [NeZero d] (B E : 𝕄) :
    evol B 1 * phiSeries (I • adL B) E = ∫ u in (0:ℝ)..1, evol B (1 - u) * E * evol B u := by sorry
