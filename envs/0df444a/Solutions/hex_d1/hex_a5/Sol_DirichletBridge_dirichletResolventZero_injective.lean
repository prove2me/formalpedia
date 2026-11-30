-- Prove2me | solution 1 for DirichletBridge.dirichletResolventZero_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:34.507968+00:00
-- url     : https://prove2.me/submissions/71f76014-10da-483f-95db-30581cc4d5c1

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_9b.hex_88.Thm_DirichletBridge_inclusion_dense
public import Theorems.hex_77.hex_cd.Thm_PolyaBridge_CoerciveForm_formInverse_injective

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
    (hbdd : Bornology.IsBounded Ω) : Function.Injective (dirichletResolventZero Ω hbdd) :=
  PolyaBridge.CoerciveForm.formInverse_injective (inclusion Ω) (inclusion_dense Ω hopen)
    (energyForm Ω) (energyForm_coercive Ω hbdd)
end DirichletBridge
