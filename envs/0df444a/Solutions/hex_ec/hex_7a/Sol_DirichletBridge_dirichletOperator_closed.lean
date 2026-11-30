-- Prove2me | solution 1 for DirichletBridge.dirichletOperator_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:48:00.695813+00:00
-- url     : https://prove2.me/submissions/6c6dc67c-48bc-48fd-9666-9b29d94aa52f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_f7.hex_89.Thm_DirichletBridge_energyForm_symmetric
public import Theorems.hex_af.hex_55.Thm_PolyaBridge_CoerciveForm_associatedOperator_closed

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
open DirichletBridge
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) : (dirichletOperator Ω hbdd).IsClosed :=
  PolyaBridge.CoerciveForm.associatedOperator_closed (inclusion Ω)
    (inclusion_dense Ω hopen) (energyForm Ω) (energyForm_coercive Ω hbdd)
    (energyForm_symmetric Ω)
end DirichletBridge
