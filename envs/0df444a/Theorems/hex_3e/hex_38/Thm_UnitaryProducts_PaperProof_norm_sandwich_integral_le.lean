-- Prove2me | Theorems.hex_3e.hex_38.Thm_UnitaryProducts_PaperProof_norm_sandwich_integral_le
-- name    : UnitaryProducts.PaperProof.norm_sandwich_integral_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:42:20.767887+00:00
-- url     : https://prove2.me/theorems/3e38aafe-333a-5505-8e32-f349145fcae2
-- title:
--   Paper Proof: norm sandwich integral le
-- statement:
--   The first derivative's norm bound before either scalar integral is evaluated.
--   Keeping this inequality separate ensures the walk-log proof uses only the
--   subsequent `v = 2u - 1` quadratures.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L198-L226
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ResolventQuadratures.lean#L198-L226

module
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_1c.hex_ff.Def_UnitaryProducts_PaperProof_ResolventQuadratures
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set MeasureTheory
open UnitaryProducts.Paper UnitaryProducts.Prose
open UnitaryProducts UnitaryProducts.PaperProof

theorem UnitaryProducts.PaperProof.norm_sandwich_integral_le {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (Z : ℝ → A) (D : A) {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hZ : ∀ u ∈ Icc (0 : ℝ) 1, ‖Z u‖ ≤
      (Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) :
    ‖∫ u : ℝ in (0 : ℝ)..1, Z u * D * Z u‖ ≤
      ‖D‖ * (∫ u : ℝ in (0 : ℝ)..1,
        ((Real.sqrt (1 - 2 * u * (1 - u) * (1 - Real.cos (w / 2))))⁻¹) ^ 2) := by sorry
