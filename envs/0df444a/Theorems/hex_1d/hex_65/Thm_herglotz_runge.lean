-- Prove2me | Theorems.hex_1d.hex_65.Thm_herglotz_runge
-- name    : herglotz_runge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:34:18.422596+00:00
-- url     : https://prove2.me/theorems/1d65c093-31fa-50a4-a077-5ca2ba442419
-- title:
--   herglotz runge: herglotz runge
-- statement:
--   **Density of Herglotz wave functions.** A solution of
--   `Δφ + k²φ = 0` on `Ω_{r_*} = F(r_*𝔻)` is approximated, with its first derivatives, uniformly on
--   `F(r𝔻̄)` (`r < r_*`) by Herglotz wave functions.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1978-L2005
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L1978-L2005

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotz_runge (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ a : CircFun, ∀ z ∈ F '' closedBall 0 r,
      ‖herglotzWave k a z - φ z‖ < ε ∧ ‖fderiv ℝ (herglotzWave k a) z - fderiv ℝ φ z‖ < ε := by sorry
