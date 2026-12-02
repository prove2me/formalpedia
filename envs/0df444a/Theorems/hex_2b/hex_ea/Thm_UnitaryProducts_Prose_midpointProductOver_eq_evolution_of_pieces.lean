-- Prove2me | Theorems.hex_2b.hex_ea.Thm_UnitaryProducts_Prose_midpointProductOver_eq_evolution_of_pieces
-- name    : UnitaryProducts.Prose.midpointProductOver_eq_evolution_of_pieces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:08.025818+00:00
-- url     : https://prove2.me/theorems/2bea813b-eae6-5e81-9a07-3d9a134f4650
-- title:
--   Prose: midpoint Product Over eq evolution of pieces
-- statement:
--   Section 3, proof of Theorem 3.6: specifically, the midpoint product of `A` over time `T`
--   is the final evolution of the family equal to its midpoint samples on open checkpoint cells.
--   The checkpoints need only be nondecreasing.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L282-L301
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L282-L301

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

theorem UnitaryProducts.Prose.midpointProductOver_eq_evolution_of_pieces {A K : ℝ → 𝕄} {T : ℝ}
    (hT : 0 < T) (hA : ∀ x ∈ Icc (0 : ℝ) 1, (A x).IsHermitian)
    (hK : ∀ x ∈ Icc (0 : ℝ) 1, (K x).IsHermitian) (n : ℕ) (s : ℕ → ℝ)
    (hs : Monotone s ∧ s 0 = 0 ∧ s n = 1)
    (hpieces : ∀ j < n, ∀ x ∈ Ioo (s j) (s (j + 1)),
      K x = A ((s j + s (j + 1)) / 2)) :
    ∃ U : ℝ → 𝕄, Paper.IsEvolution (fun t ↦ K (t / T)) U 0 T ∧
      Paper.midpointProductOver A T n s = U T := by sorry
