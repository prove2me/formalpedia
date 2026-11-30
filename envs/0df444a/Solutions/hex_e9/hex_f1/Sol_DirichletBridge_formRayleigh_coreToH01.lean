-- Prove2me | solution 1 for DirichletBridge.formRayleigh_coreToH01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:59.172145+00:00
-- url     : https://prove2.me/submissions/4a4df24e-5c80-4b6b-9b80-fc3e26de06bf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (u : SmoothCore Ω) :
    PolyaBridge.CoreMinmax.formRayleigh (energyForm Ω) (value Ω) (coreToH01 Ω u) =
      rayleigh (u : ℂ → ℝ) := by
  rw [PolyaBridge.CoreMinmax.formRayleigh, energyForm_self, energy,
    gradient_coreToH01, gradient_coreToH01, value_coreToH01, rayleigh,
    l2NormSq_core, dirichletEnergy_core]
  rfl
end DirichletBridge
