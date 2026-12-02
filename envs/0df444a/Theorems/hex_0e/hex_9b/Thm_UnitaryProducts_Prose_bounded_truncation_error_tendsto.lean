-- Prove2me | Theorems.hex_0e.hex_9b.Thm_UnitaryProducts_Prose_bounded_truncation_error_tendsto
-- name    : UnitaryProducts.Prose.bounded_truncation_error_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:59.36905+00:00
-- url     : https://prove2.me/theorems/0e9b7146-ba97-569a-9e80-7d1bf5f9e335
-- title:
--   Prose: bounded truncation error tendsto
-- statement:
--   Section 3, after Theorem 3.6 and in the unnumbered bit-transfer estimate: bounded changed-entry
--   counts
--   make the bit-error bound tend to zero, even when the count depends on the precision.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L140-L149
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L140-L149

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.bounded_truncation_error_tendsto (σ : ℕ → ℕ) (S : ℕ) (hσ : ∀ k, σ k ≤ S) :
    Tendsto (fun k : ℕ ↦ Real.sqrt 2 * σ k * ((2 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by sorry
