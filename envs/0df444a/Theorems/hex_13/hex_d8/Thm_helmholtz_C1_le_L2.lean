-- Prove2me | Theorems.hex_13.hex_d8.Thm_helmholtz_C1_le_L2
-- name    : helmholtz_C1_le_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:35:16.714128+00:00
-- url     : https://prove2.me/theorems/13d85608-27af-5f23-848b-f24b27cb12ee
-- title:
--   helmholtz C1 le L2: helmholtz C1 le L2
-- statement:
--   **Interior estimate**: values and first derivatives of a Helmholtz solution are controlled by
--   its `L²` norm on a neighbouring disk.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4388-L4476
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4388-L4476

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem helmholtz_C1_le_L2 {k : ℝ} (hk : 0 < k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ (u : ℂ → ℂ) (x : ℂ), IsHelmholtzOn k u (ball x δ) →
      ‖u x‖ ≤ C * Real.sqrt (∫ z in closedBall x (δ / 2), ‖u z‖ ^ 2) ∧
      ‖fderiv ℝ u x‖ ≤ C * Real.sqrt (∫ z in closedBall x (δ / 2), ‖u z‖ ^ 2) := by sorry
