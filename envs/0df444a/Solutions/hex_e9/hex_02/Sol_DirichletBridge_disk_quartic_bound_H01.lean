-- Prove2me | solution 1 for DirichletBridge.disk_quartic_bound_H01
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:54.007482+00:00
-- url     : https://prove2.me/submissions/47bbc664-d83d-4442-9e3f-22dd1c0b6eb0

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_68.hex_f9.Thm_DirichletBridge_disk_quartic_bound_core
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add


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
theorem _root_.solution (u : H01 unitDisk) :
    ‖inclusion unitDisk u‖ ^ 4 ≤
      (‖diskGreen (inclusion unitDisk u)‖ * ‖inclusion unitDisk u‖) * energy unitDisk u := by
  let S : Set (H01 unitDisk) := {v | ‖inclusion unitDisk v‖ ^ 4 ≤
    (‖diskGreen (inclusion unitDisk v)‖ * ‖inclusion unitDisk v‖) * energy unitDisk v}
  have hE : Continuous (energy unitDisk) :=
    ((gradient unitDisk 0).continuous.norm.pow 2).add
      ((gradient unitDisk 1).continuous.norm.pow 2)
  have hS : IsClosed S := isClosed_le ((inclusion unitDisk).continuous.norm.pow 4)
    (((diskGreen.continuous.comp (inclusion unitDisk).continuous).norm.mul
      (inclusion unitDisk).continuous.norm).mul hE)
  have hcore : Set.range (coreToH01 unitDisk) ⊆ S := by
    rintro v ⟨w, rfl⟩
    exact disk_quartic_bound_core w
  exact closure_minimal hcore hS (coreToH01_dense unitDisk u)
end DirichletBridge
