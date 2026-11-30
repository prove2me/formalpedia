-- Prove2me | solution 1 for DirichletBridge.inner_coreValue_coreDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:42.203715+00:00
-- url     : https://prove2.me/submissions/ec5128fd-ebe4-4307-9834-3107dd4e0135

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω Δ : Set ℂ) (u : SmoothCore Ω)
    (w : SmoothCore Δ) (v : ℂ) :
    ⟪coreValue Ω u, coreDeriv Δ v w⟫_ℝ =
      ∫ z, (u : ℂ → ℝ) z * fderiv ℝ (w : ℂ → ℝ) z v := by
  rw [inner_realL2]
  apply integral_congr_ae
  filter_upwards [(core_memLp Ω u).coeFn_toLp,
    (core_deriv_memLp Δ w v).coeFn_toLp] with z hu hw
  change (core_memLp Ω u).toLp _ z * (core_deriv_memLp Δ w v).toLp _ z = _
  rw [hu, hw]
end DirichletBridge
