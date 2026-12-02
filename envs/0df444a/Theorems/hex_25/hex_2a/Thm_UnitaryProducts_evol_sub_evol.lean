-- Prove2me | Theorems.hex_25.hex_2a.Thm_UnitaryProducts_evol_sub_evol
-- name    : UnitaryProducts.evol_sub_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:17:28.761819+00:00
-- url     : https://prove2.me/theorems/252a32e4-9349-58da-8ac5-f2ec912bbce2
-- title:
--   Unitary Products: evol sub evol
-- statement:
--   **Duhamel for two constant Hamiltonians**:
--   `e^{-iA} - e^{-iB} = -i ∫₀¹ e^{-i(1-u)A} (A - B) e^{-iuB} du`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L56-L80
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L56-L80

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

theorem UnitaryProducts.evol_sub_evol (A B : 𝕄) :
    evol A 1 - evol B 1 = -I • ∫ u in (0:ℝ)..1, evol A (1 - u) * (A - B) * evol B u := by sorry
