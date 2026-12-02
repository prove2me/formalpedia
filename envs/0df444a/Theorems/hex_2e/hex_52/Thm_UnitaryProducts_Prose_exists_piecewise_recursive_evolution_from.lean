-- Prove2me | Theorems.hex_2e.hex_52.Thm_UnitaryProducts_Prose_exists_piecewise_recursive_evolution_from
-- name    : UnitaryProducts.Prose.exists_piecewise_recursive_evolution_from
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:59:49.688756+00:00
-- url     : https://prove2.me/theorems/2e52cb16-25ee-5550-a8f3-62fb46bd35b2
-- title:
--   Prose: exists piecewise recursive evolution from
-- statement:
--   Section 2.1: the piecewise-constant recursion on an interval with any initial time.
--   The cell endpoints are `a + switchTime τ j`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L192-L223
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L192-L223

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.exists_piecewise_recursive_evolution_from {H : ℝ → 𝕄} {τ : ℕ → ℝ}
    {G : ℕ → 𝕄} (a : ℝ) (hτ : ∀ j, 0 < τ j) (n : ℕ)
    (hG : ∀ j < n, (G j).IsHermitian)
    (hp : ∀ j < n, ∀ t ∈ Ioo (a + switchTime τ j) (a + switchTime τ (j + 1)),
      H t = G j) :
    ∃ U : ℝ → 𝕄, Continuous U ∧ U a = 1 ∧
      (∀ t, star (U t) * U t = 1) ∧
      U (a + switchTime τ n) = pieceProduct τ G n ∧
      (∀ j < n, ∀ t ∈ Icc (a + switchTime τ j) (a + switchTime τ (j + 1)),
        U t = evol (G j) (t - (a + switchTime τ j)) * U (a + switchTime τ j)) ∧
      (∀ t ∈ Icc a (a + switchTime τ n),
        (∀ j ≤ n, t ≠ a + switchTime τ j) → HasDerivAt U (-I • (H t * U t)) t) := by sorry
