-- Prove2me | solution 1 for DirichletBridge.inclusion_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:33:14.050203+00:00
-- url     : https://prove2.me/submissions/bdcdf41e-f4c3-4fab-831b-d9ec3c6e46fa

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_85.hex_ec.Thm_DirichletBridge_inclusion_eq_zero_imp

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Topology
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω) :
    Function.Injective (inclusion Ω) := by
  intro u w huw
  apply sub_eq_zero.mp
  apply inclusion_eq_zero_imp Ω hΩ (u - w)
  rw [map_sub, huw, sub_self]
end DirichletBridge
