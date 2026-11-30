-- Prove2me | Theorems.hex_34.hex_84.Thm_abs_le_boundary_dist
-- name    : abs_le_boundary_dist
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:04:45.451307+00:00
-- url     : https://prove2.me/theorems/3484be86-2b0c-5249-a0cb-2013115c7c7e
-- title:
--   abs le boundary dist: abs le boundary dist
-- statement:
--   Functions vanishing on `𝕋` are `O(1 - |z|)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L247-L274
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L247-L274

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem abs_le_boundary_dist {w : ℂ → ℝ} (hw : DiskNice w) :
    ∃ L, 0 ≤ L ∧ (∀ z ∈ closedBall (0 : ℂ) 1, ‖fderiv ℝ w z‖ ≤ L) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, |w z| ≤ L * (1 - ‖z‖) := by sorry
