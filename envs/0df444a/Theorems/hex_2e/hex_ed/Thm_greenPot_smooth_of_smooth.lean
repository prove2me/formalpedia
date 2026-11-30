-- Prove2me | Theorems.hex_2e.hex_ed.Thm_greenPot_smooth_of_smooth
-- name    : greenPot_smooth_of_smooth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:49.571861+00:00
-- url     : https://prove2.me/theorems/2eed1bd7-d1b2-51f1-9f59-ca69b7dfd3c2
-- title:
--   green Pot smooth of smooth: green Pot smooth of smooth
-- statement:
--   **Smoothness of the Green potential of a smooth density.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6272-L6286
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6272-L6286

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem greenPot_smooth_of_smooth {X : ℂ → ℝ} (hX : ContDiff ℝ (⊤ : ℕ∞) X)
    (hXc : HasCompactSupport X) {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₀1 : ρ₀ < 1)
    (hsupp : ∀ x, ρ₀ < ‖x‖ → X x = 0) :
    ∃ R > 1, ContDiffOn ℝ (⊤ : ℕ∞) (greenPot X) (ball 0 R) := by sorry
