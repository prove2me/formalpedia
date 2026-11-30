-- Prove2me | solution 1 for Annulus.volume_frame_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:23.411668+00:00
-- url     : https://prove2.me/submissions/747a15fe-4ff4-468d-b1fc-1ea80de5c073

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_f1.hex_5d.Thm_Annulus_measurePreserving_frame

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (c e : Plane) (he : ‖e‖ = 1) (S : Set Plane) :
    volume (frame c e ⁻¹' S) = volume S := by
  have h : MeasurePreserving (frameEquiv c e he) volume volume := measurePreserving_frame c e he
  exact h.measure_preimage_equiv S
end Annulus
