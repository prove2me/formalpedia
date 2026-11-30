-- Prove2me | solution 1 for Annulus.volume_carrier_inter_unitDisk_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:01.305527+00:00
-- url     : https://prove2.me/submissions/0b4e0398-b26a-4dcd-93ec-e73b5e0d7b85

module
public import Definitions.hex_51.hex_80.Def_PlanksLean_Overlap_Dense
public import Definitions.hex_de.hex_ca.Def_PlanksLean_Overlap_Vitali
public import Definitions.hex_53.hex_d8.Def_PlanksLean_Overlap_Pruning
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Theorems.hex_aa.hex_3f.Thm_Annulus_Plank_carrier_eq
public import Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : Plank) :
    volume (P.carrier ∩ unitDisk) ≤ ENNReal.ofReal (2 * P.width) := by
  rw [P.carrier_eq, unitDisk]
  refine (volume_strip_inter_ball_le P.norm_n P.mid (P.width / 2) 0 1).trans ?_
  apply ENNReal.ofReal_le_ofReal; linarith
end Annulus
