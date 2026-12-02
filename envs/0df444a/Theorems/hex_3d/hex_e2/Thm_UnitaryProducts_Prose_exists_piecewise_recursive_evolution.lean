-- Prove2me | Theorems.hex_3d.hex_e2.Thm_UnitaryProducts_Prose_exists_piecewise_recursive_evolution
-- name    : UnitaryProducts.Prose.exists_piecewise_recursive_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:31:54.848074+00:00
-- url     : https://prove2.me/theorems/3de292e6-7603-5d27-a908-44b1252c5a69
-- title:
--   Prose: exists piecewise recursive evolution
-- statement:
--   Section 2.1, piecewise-constant recursion: the joined curve has the displayed formula
--   on every closed cell, is continuous and unitary, ends at the product, and solves the equation
--   away from precisely the partition nodes. The initial time is translated to zero.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L105-L187
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/LocalSteps.lean#L105-L187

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

theorem UnitaryProducts.Prose.exists_piecewise_recursive_evolution {H : ℝ → 𝕄} {τ : ℕ → ℝ} {G : ℕ → 𝕄}
    (hτ : ∀ j, 0 < τ j) (n : ℕ) (hG : ∀ j < n, (G j).IsHermitian)
    (hp : ∀ j < n, ∀ t ∈ Ioo (switchTime τ j) (switchTime τ (j + 1)), H t = G j) :
    ∃ U : ℝ → 𝕄, Continuous U ∧ U 0 = 1 ∧
      (∀ t, star (U t) * U t = 1) ∧ U (switchTime τ n) = pieceProduct τ G n ∧
      (∀ j < n, ∀ t ∈ Icc (switchTime τ j) (switchTime τ (j + 1)),
        U t = evol (G j) (t - switchTime τ j) * U (switchTime τ j)) ∧
      (∀ t ∈ Icc 0 (switchTime τ n),
        (∀ j ≤ n, t ≠ switchTime τ j) → HasDerivAt U (-I • (H t * U t)) t) := by sorry
