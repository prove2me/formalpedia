-- Prove2me | Theorems.hex_28.hex_d3.Thm_crossings_of_resonances
-- name    : crossings_of_resonances
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:43:19.538657+00:00
-- url     : https://prove2.me/theorems/28d32e63-66e0-5e98-8e5f-0f157917d9c5
-- title:
--   crossings of resonances: crossings of resonances
-- statement:
--   **From resonances to crossings.** Let `F` be holomorphic and
--   injective on a neighbourhood of the closed unit disk, `k > 0` and `m` with
--   `λ_m(F(𝔻)) ≤ k²`. Then there is `α₀ < 2π` such that for every
--   `α ∈ (α₀, 2π)` the path `r ↦ U_{r,k}` has at least `m` crossings of `e^{iα}` in `(0, 1)`,
--   counted with multiplicity.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3094-L3223
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L3094-L3223

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem crossings_of_resonances (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {m : ℕ}
    (hlam : dirichletEigenvalue (F '' ball 0 1) m ≤ ENNReal.ofReal (k ^ 2)) :
    ∃ α₀ < 2 * π, ∀ α ∈ Ioo α₀ (2 * π),
      (m : ℕ∞) ≤ crossingCount (holU F k) α (Ioo 0 1) := by sorry
