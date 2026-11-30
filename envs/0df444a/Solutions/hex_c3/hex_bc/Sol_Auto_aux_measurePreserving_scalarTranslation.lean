-- Prove2me | solution 1 for Auto.aux_measurePreserving_scalarTranslation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:06:29.858928+00:00
-- url     : https://prove2.me/submissions/be058fc7-bdb2-43a4-beb5-db55c6791d06

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_6e.hex_18.Thm_Auto_aux_measurePreserving_scalarAffine

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (c : RealVector d → ℝ)
    (hc : Continuous c) :
    MeasurePreserving (fun p : ℝ × RealVector d => (p.1 + c p.2, p.2))
      volume volume := by
  have hnegProd : MeasurePreserving
      (Prod.map (fun q : ℝ => -q) (id : RealVector d → RealVector d))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d)))
      ((volume : Measure ℝ).prod (volume : Measure (RealVector d))) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (RealVector d)))
  have hneg : MeasurePreserving
      (fun p : ℝ × RealVector d => (-p.1, p.2))
      (volume : Measure (ℝ × RealVector d)) (volume : Measure (ℝ × RealVector d)) := by
    convert hnegProd using 1 <;> rfl
  convert (aux_measurePreserving_scalarAffine d c hc).comp hneg using 1
  funext p
  rcases p with ⟨q, t⟩
  apply Prod.ext
  · simp only [Function.comp_apply]
    ring
  · rfl
end Auto
