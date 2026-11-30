-- Prove2me | solution 1 for DirichletBridge.complexDirichletOperator_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:51:11.048842+00:00
-- url     : https://prove2.me/submissions/365b0006-832e-4c04-8f73-2dccf7e33fa3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_96.hex_4a.Thm_DirichletBridge_complexDirichletOperator_selfAdjoint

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
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : (complexDirichletOperator Ω hbdd).IsClosed :=
  (complexDirichletOperator_selfAdjoint Ω hopen hbdd).isClosed
end DirichletBridge
