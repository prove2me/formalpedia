-- Prove2me | solution 1 for Auto.aux_measurePreserving_singlyCancellativeA2GroupedReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:42:11.125066+00:00
-- url     : https://prove2.me/submissions/154c0b12-99a9-4ff9-84fe-d7a675bd925a

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k d : ℕ) :
    MeasurePreserving (aux_singlyCancellativeA2GroupedReorder k d) volume volume := by
  let P := (RealVector k × ℝ) × (RealVector k × ℝ)
  have hassoc₁ : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (P × RealVector (d + 1)) × ℝ ≃ᵐ P × (RealVector (d + 1) × ℝ)) volume volume :=
    volume_preserving_prodAssoc
  have hswap : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl P)
        (MeasurableEquiv.prodComm : RealVector (d + 1) × ℝ ≃ᵐ ℝ × RealVector (d + 1)))
      volume volume := by
    change MeasurePreserving
      (Prod.map (id : P → P) (Prod.swap : RealVector (d + 1) × ℝ → ℝ × RealVector (d + 1)))
      volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure P)).prod
        (aux_volume_preserving_prod_swap (volume : Measure (RealVector (d + 1)))
          (volume : Measure ℝ))
  have hassoc₂ : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      P × (ℝ × RealVector (d + 1)) ≃ᵐ (P × ℝ) × RealVector (d + 1)) volume volume :=
    volume_preserving_prodAssoc.symm
  change MeasurePreserving
    (MeasurableEquiv.prodAssoc.symm ∘
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl P)
        (MeasurableEquiv.prodComm : RealVector (d + 1) × ℝ ≃ᵐ ℝ × RealVector (d + 1))) ∘
        MeasurableEquiv.prodAssoc)) volume volume
  exact hassoc₂.comp (hswap.comp hassoc₁)
end Auto
