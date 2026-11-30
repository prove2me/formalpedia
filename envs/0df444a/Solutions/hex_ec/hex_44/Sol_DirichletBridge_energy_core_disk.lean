-- Prove2me | solution 1 for DirichletBridge.energy_core_disk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:21.705897+00:00
-- url     : https://prove2.me/submissions/f0500a55-dcc2-4982-ac1c-052587d00619

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_02.hex_7b.Thm_dirichletEnergy_test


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
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (u : SmoothCore unitDisk) :
    energy unitDisk (coreToH01 unitDisk u) =
      ∫ z in unitDisk, ‖fderiv ℝ (u : ℂ → ℝ) z‖ ^ 2 := by
  change ‖coreDeriv unitDisk 1 u‖ ^ 2 + ‖coreDeriv unitDisk Complex.I u‖ ^ 2 = _
  have h := congrArg ENNReal.toReal
    ((dirichletEnergy_core unitDisk u).symm.trans (dirichletEnergy_test u.property))
  rw [ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun z => sq_nonneg _)] at h
  exact h
end DirichletBridge
