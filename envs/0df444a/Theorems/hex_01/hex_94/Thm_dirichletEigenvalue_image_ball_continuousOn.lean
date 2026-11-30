-- Prove2me | Theorems.hex_01.hex_94.Thm_dirichletEigenvalue_image_ball_continuousOn
-- name    : dirichletEigenvalue_image_ball_continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:32.679646+00:00
-- url     : https://prove2.me/theorems/019472c2-39cf-5b77-8d22-3968a88f5652
-- title:
--   dirichlet Eigenvalue image ball continuous On: dirichlet Eigenvalue image ball continuous On
-- statement:
--   `r ↦ λ_j(F(r𝔻))` is continuous on `(0, 1]`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7945-L8000
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L7945-L8000

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Metric Filter Topology Complex

theorem dirichletEigenvalue_image_ball_continuousOn (F : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U)
    (hinj : InjOn F U) (j : ℕ) :
    ContinuousOn (fun r : ℝ => dirichletEigenvalue (F '' ball 0 r) j) (Ioc 0 1) := by sorry
