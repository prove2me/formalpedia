-- Prove2me | solution 1 for helmholtz_runge_entire
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:03.398921+00:00
-- url     : https://prove2.me/submissions/d0d29c70-dce8-4c06-8b08-dfaa2d4b6f81

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9f.hex_c1.Thm_helmholtz_runge_entire_proof


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) {φ : ℂ → ℂ}
    (hφ : IsHelmholtzOn k φ (F '' ball 0 rs)) {r : ℝ} (hr : r ∈ Ioo 0 rs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ψ : ℂ → ℂ, IsHelmholtzOn k ψ univ ∧ ∀ z ∈ F '' closedBall 0 r,
      ‖ψ z - φ z‖ < ε ∧ ‖fderiv ℝ ψ z - fderiv ℝ φ z‖ < ε :=
  helmholtz_runge_entire_proof F U hU hDU hF hinj hk hrs hφ hr hε
