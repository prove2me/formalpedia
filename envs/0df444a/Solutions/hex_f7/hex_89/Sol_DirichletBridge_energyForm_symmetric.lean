-- Prove2me | solution 1 for DirichletBridge.energyForm_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:35.337308+00:00
-- url     : https://prove2.me/submissions/eccda869-fef9-4825-8e2a-4a99af331e8d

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
theorem _root_.solution (Ω : Set ℂ) (u v : H01 Ω) :
    energyForm Ω u v = energyForm Ω v u := by
  simp only [energyForm_apply, real_inner_comm]
end DirichletBridge
