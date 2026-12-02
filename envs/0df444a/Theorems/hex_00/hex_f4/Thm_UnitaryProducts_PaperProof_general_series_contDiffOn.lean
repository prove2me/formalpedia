-- Prove2me | Theorems.hex_00.hex_f4.Thm_UnitaryProducts_PaperProof_general_series_contDiffOn
-- name    : UnitaryProducts.PaperProof.general_series_contDiffOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:24:03.373158+00:00
-- url     : https://prove2.me/theorems/00f44557-a56a-5cc7-a5cd-bd72bbca0261
-- title:
--   Paper Proof: general series cont Diff On
-- statement:
--   Continuous differentiability of equation `eq:series-derivative`: analytic
--   power-series evaluation composed with two arbitrary `C¹` paths.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L429-L442
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L429-L442

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.general_series_contDiffOn [NeZero d] {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    {Ω D : ℝ → 𝕄} {S : Set ℝ} {w : ℝ} (hw : w < 2 * π)
    (hΩ : ∀ s ∈ S, (Ω s).IsHermitian)
    (hwidth : ∀ s (hs : s ∈ S), ∀ p q,
      |(hΩ s hs).eigenvalues p - (hΩ s hs).eigenvalues q| ≤ w)
    (hcΩ : ContDiffOn ℝ 1 Ω S) (hcD : ContDiffOn ℝ 1 D S) :
    ContDiffOn ℝ 1 (fun s ↦ commutatorSeries c (Ω s) (D s)) S := by sorry
