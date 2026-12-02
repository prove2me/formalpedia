-- Prove2me | Theorems.hex_38.hex_14.Thm_UnitaryProducts_Paper_jrs_coefficient_tracked_band
-- name    : UnitaryProducts.Paper.jrs_coefficient_tracked_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:22:16.339957+00:00
-- url     : https://prove2.me/theorems/3814bf0c-a8f7-5700-b3ac-25f089ae9209
-- title:
--   Paper: jrs coefficient tracked band
-- statement:
--   Unbundles `jrsCoefficientTracked`: its hypothesis is exactly a band of $m$ eigenvalues
--   (`band`, Definition 2.5) of a $C^2$ family together with a positive continuous lower bound $g$ on
--   its spectral gap, and its endpoint projectors are the band's. The Jansen–Ruskai–Seiler consumers
--   use it to translate between the two forms.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L534-L549
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/FineStepBounds.lean#L534-L549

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

theorem UnitaryProducts.Paper.jrs_coefficient_tracked_band (F : ℝ → 𝕄)
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, (F s).IsHermitian)
    (m : ℕ) (g : ℝ → ℝ) (B : ℝ → Set ℝ) :
    ((jrsCoefficientTracked F hF m g B).1 ↔
      ContDiffOn ℝ 2 F (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), 0 < g s ∧
        ∀ i j, (hF s hs).eigenvalues i ∈ B s → (hF s hs).eigenvalues j ∉ B s →
          g s ≤ |(hF s hs).eigenvalues i-(hF s hs).eigenvalues j|) ∧
      (band F hF m B).1) ∧
    (jrsCoefficientTracked F hF m g B).2.1 = (band F hF m B).2 := by sorry
