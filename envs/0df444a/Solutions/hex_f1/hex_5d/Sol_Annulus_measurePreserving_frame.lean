-- Prove2me | solution 1 for Annulus.measurePreserving_frame
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:16:26.335465+00:00
-- url     : https://prove2.me/submissions/3edd00e3-3f05-4257-b0f7-2be0d2902e7e

module
public import Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
public import Definitions.hex_62.hex_2e.Def_PlanksLean_Overlap_Basic
public import Theorems.hex_57.hex_69.Thm_Annulus_rotLin_inner

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (c e : Plane) (he : ‖e‖ = 1) :
    MeasurePreserving (frame c e) volume volume := by
  let L : Plane ≃ₗᵢ[ℝ] Plane :=
    (LinearMap.isometryOfInner (rotLin e) (rotLin_inner he)).toLinearIsometryEquiv rfl
  let E : Plane ≃ᵐ ℝ × ℝ := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    MeasurableEquiv.finTwoArrow
  have hE : MeasurePreserving E volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hEs : MeasurePreserving E.symm volume volume := hE.symm
  have hL : MeasurePreserving L volume volume := L.measurePreserving
  have hT : MeasurePreserving (fun x : Plane => c + x) volume volume :=
    measurePreserving_add_left volume c
  have hcomp := hT.comp (hL.comp hEs)
  convert hcomp using 1
  funext p
  simp only [Function.comp_apply]
  have : L (E.symm p) = p.1 • e + p.2 • J e := by
    rfl
  rw [this, frame, add_assoc]
end Annulus
