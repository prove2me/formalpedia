-- Prove2me | Theorems.hex_35.hex_4a.Thm_minmax_lower
-- name    : minmax_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:32.465286+00:00
-- url     : https://prove2.me/theorems/354a7fa8-03e0-5cbe-91d0-274c005d9508
-- title:
--   minmax lower: minmax lower
-- statement:
--   **Lower bound** for the weighted min–max values.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L9077-L9123
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L9077-L9123

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}

theorem minmax_lower (hw : WeightOK a A) {n m : ℕ} {e : ℕ → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))} {μ : ℕ → ℝ}
    (hpos : ∀ i < m, 0 < μ i)
    (hmax : ∀ i < m, ∀ x, (∀ l < i, ⟪e l, x⟫_ℝ = 0) →
      ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ μ i * ‖x‖ ^ 2)
    (hstop : m < n → ∀ x, (∀ l < m, ⟪e l, x⟫_ℝ = 0) → ⟪greenOp hw.meas hw.bound x, x⟫_ℝ ≤ 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (hfin : minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j < ⊤) :
    j ≤ m ∧ ENNReal.ofReal (1 / μ (j - 1)) ≤
      minmax (testFunctions (ball 0 1)) (wRayleigh (fun η => a η ^ 2)) j := by sorry
