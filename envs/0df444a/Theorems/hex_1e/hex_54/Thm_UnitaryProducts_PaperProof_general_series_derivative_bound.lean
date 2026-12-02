-- Prove2me | Theorems.hex_1e.hex_54.Thm_UnitaryProducts_PaperProof_general_series_derivative_bound
-- name    : UnitaryProducts.PaperProof.general_series_derivative_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:29:38.003895+00:00
-- url     : https://prove2.me/theorems/1e54674a-a9b3-5257-a22b-f82d5916a351
-- title:
--   Paper Proof: general series derivative bound
-- statement:
--   The norm estimate in equation `eq:series-derivative` for independent paths.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L395-L425
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/GeneralSeries.lean#L395-L425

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

theorem UnitaryProducts.PaperProof.general_series_derivative_bound [NeZero d] {c : ℕ → ℝ}
    (hc : NonnegativeSeries c) {Ω D : ℝ → 𝕄} {Ωd Dd : 𝕄} {S : Set ℝ} {s : ℝ}
    (hΩd : HasDerivWithinAt Ω Ωd S s) (hDd : HasDerivWithinAt D Dd S s)
    (hu : UniqueDiffWithinAt ℝ S s) (hΩ : (Ω s).IsHermitian)
    {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π)
    (hwidth : ∀ p q, |hΩ.eigenvalues p - hΩ.eigenvalues q| ≤ w) :
    ‖derivWithin (fun t ↦ commutatorSeries c (Ω t) (D t)) S s‖ ≤
      scalarSeries c w * ‖Dd‖ + 2 * deriv (scalarSeries c) w * ‖Ωd‖ * ‖D s‖ := by sorry
