-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_self_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:06.571233+00:00
-- url     : https://prove2.me/submissions/be4eef53-69a6-4294-9e63-fc7f8687e83e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_8e.hex_fe.Thm_DirichletBridge_complexEnergyForm_parts

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (u : ComplexH01 Ω) :
    (complexEnergyForm Ω u u).re =
      energyForm Ω (realH01Part Ω hΩ u) (realH01Part Ω hΩ u) +
      energyForm Ω (imagH01Part Ω hΩ u) (imagH01Part Ω hΩ u) := by
  rw [complexEnergyForm_parts Ω hΩ]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, add_zero]
end DirichletBridge
