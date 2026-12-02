-- Prove2me | Theorems.hex_2d.hex_90.Thm_UnitaryProducts_Paper_truncation_error
-- name    : UnitaryProducts.Paper.truncation_error
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:34.035275+00:00
-- url     : https://prove2.me/theorems/2d90a81a-3d5c-515d-9e3e-f954a005a39c
-- title:
--   Paper: truncation error
-- statement:
--   The facts of the paragraph before Example 3.2, bundled with a Duhamel bound:
--   (1) the Schur test $\|E\|\le s\|E\|_{\max}$ for a Hermitian $s$-sparse $E$; (2) for an odd
--   function $F$ and Hermitian $A$, $A^{(F)}$ is Hermitian, zero entries stay zero, and
--   $\|A-A^{(F)}\|\le s\|A-A^{(F)}\|_{\max}$ when $A$ is $s$-sparse; (3) if $H^{(F)}=G_j$ on the open
--   pieces of a partition of $[0,T]$ with positive durations $\tau_j$, the induced product is within
--   $\int_0^T\|H-H^{(F)}\|\,dt$ of $U(T)$ (equation (2.3)).
--
--   `truncation_sparse` is (1) and (2); `truncation_bits` uses all three. Only the oddness of $F$ is
--   used.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L89-L137
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L89-L137

module
public import Definitions.hex_60.hex_9e.Def_UnitaryProducts_Paper_Preliminaries
public import Definitions.hex_fc.hex_d3.Def_UnitaryProducts_Paper_FineStepBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Paper.truncation_error :
    (∀ (E : 𝕄) (s : ℕ), E.IsHermitian → (sparsity s E).1 →
      ‖E‖ ≤ s * (sparsity s E).2) ∧
    (∀ (F : ℝ → ℝ), (∀ x, F (-x) = -F x) →
      ∀ A : 𝕄, A.IsHermitian →
      ((levelFunctionData F).1 A).IsHermitian ∧
      (∀ i j, A i j = 0 → (levelFunctionData F).1 A i j = 0) ∧
      ∀ s : ℕ, (sparsity s A).1 →
        ‖A-(levelFunctionData F).1 A‖ ≤
          s * (sparsity s (A-(levelFunctionData F).1 A)).2) ∧
    (∀ (H U : ℝ → 𝕄) (τ : ℕ → ℝ) (G : ℕ → 𝕄) (n : ℕ) (F : ℝ → ℝ),
      (∀ x, F (-x) = -F x) → 0 < n → (∀ j, 0 < τ j) →
      IsRegulated H 0 (UnitaryProducts.switchTime τ n) →
      (∀ t ∈ Icc 0 (UnitaryProducts.switchTime τ n), (H t).IsHermitian) →
      IsEvolution H U 0 (UnitaryProducts.switchTime τ n) →
      (∀ j < n, ∀ t ∈ Ioo (UnitaryProducts.switchTime τ j) (UnitaryProducts.switchTime τ (j+1)),
        (levelFunctionData F).1 (H t) = G j) →
      ‖UnitaryProducts.pieceProduct τ G n-U (UnitaryProducts.switchTime τ n)‖ ≤
        ∫ t in (0:ℝ)..UnitaryProducts.switchTime τ n, ‖H t-(levelFunctionData F).1 (H t)‖) := by sorry
