-- Prove2me | Theorems.hex_1b.hex_8a.Thm_UnitaryProducts_norm_evol_sub_evol_le_exp
-- name    : UnitaryProducts.norm_evol_sub_evol_le_exp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:17:28.690379+00:00
-- url     : https://prove2.me/theorems/1b8a3277-4e6b-582d-8161-ba8dc20336cc
-- title:
--   Unitary Products: norm evol sub evol le exp
-- statement:
--   `‖e^{-ivA} - e^{-ivB}‖ ≤ |v| ‖A - B‖ e^{max(‖A‖, ‖B‖)}` for `|v| ≤ 1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L38-L52
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L38-L52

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

theorem UnitaryProducts.norm_evol_sub_evol_le_exp (A B : 𝕄) {v : ℝ} (hv : |v| ≤ 1) :
    ‖evol A v - evol B v‖ ≤ |v| * ‖A - B‖ * Real.exp (max ‖A‖ ‖B‖) := by sorry
