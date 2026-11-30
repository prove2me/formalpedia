-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:49:48.964132+00:00
-- url     : https://prove2.me/submissions/0e208941-b21e-4352-a7c9-7e9aa8d5834d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c9.hex_23.Thm_PolyaBridge_CoerciveForm_form_self_nonneg
public import Theorems.hex_fe.hex_64.Thm_DirichletBridge_complexEnergyForm_self_re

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
    (hbdd : Bornology.IsBounded Ω) (u : ComplexH01 Ω) :
    0 ≤ (complexEnergyForm Ω u u).re := by
  rw [complexEnergyForm_self_re Ω hΩ]
  exact add_nonneg
    (PolyaBridge.CoerciveForm.form_self_nonneg _ (energyForm_coercive Ω hbdd) _)
    (PolyaBridge.CoerciveForm.form_self_nonneg _ (energyForm_coercive Ω hbdd) _)
end DirichletBridge
