-- Prove2me | Theorems.hex_34.hex_4d.Thm_partial_trace_counting
-- name    : partial_trace_counting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:44:58.680292+00:00
-- url     : https://prove2.me/theorems/344df719-b4a7-5786-9384-ec1a43557fe7
-- title:
--   partial trace counting: partial trace counting
-- statement:
--   **Partial-trace counting estimate.** If `λ_m(F(𝔻)) ≤ k²`, then
--   `2πm ≤ ∫₀¹ Φ_m(L_{r,k}) dr`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3235-L3298
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3235-L3298

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric

theorem partial_trace_counting (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ} (hm : 1 ≤ m)
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ENNReal.ofReal (2 * π * m) ≤ ∫⁻ r in Ico 0 1, kyFan m (holL F k r) := by sorry
