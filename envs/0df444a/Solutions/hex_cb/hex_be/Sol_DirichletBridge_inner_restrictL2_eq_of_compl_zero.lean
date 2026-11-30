-- Prove2me | solution 1 for DirichletBridge.inner_restrictL2_eq_of_compl_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:49.496225+00:00
-- url     : https://prove2.me/submissions/b4de130f-1731-4a44-abf5-476f66133218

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
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (f g : RealL2) (hf : restrictL2 Ωᶜ f = 0) (hg : restrictL2 Ωᶜ g = 0) :
    ⟪restrictL2 Ω f, restrictL2 Ω g⟫_ℝ = ⟪f, g⟫_ℝ := by
  have hfg : restrictL2 Ωᶜ (f - g) = 0 := by rw [map_sub, hf, hg, sub_self]
  have h := norm_sub_sq_real f g
  have h' := norm_sub_sq_real (restrictL2 Ω f) (restrictL2 Ω g)
  rw [← map_sub, norm_restrictL2_eq_of_compl_zero Ω hΩ (f - g) hfg,
    norm_restrictL2_eq_of_compl_zero Ω hΩ f hf,
    norm_restrictL2_eq_of_compl_zero Ω hΩ g hg] at h'
  linarith
end DirichletBridge
