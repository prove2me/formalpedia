-- Prove2me | solution 1 for Auto.aux_measurePreserving_fourBlockTranspose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:45:39.021035+00:00
-- url     : https://prove2.me/submissions/1d162462-4fa2-4b85-a4b3-9eae4567a97d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
public import Theorems.hex_94.hex_24.Thm_Auto_aux_measurePreserving_prodCongr

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    (A B C D : Type*) [MeasureSpace A] [MeasureSpace B]
    [MeasureSpace C] [MeasureSpace D]
    [SFinite (volume : Measure A)] [SFinite (volume : Measure B)]
    [SFinite (volume : Measure C)] [SFinite (volume : Measure D)] :
    MeasurePreserving (aux_fourBlockTranspose A B C D) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (A × B) × (C × D) ≃ᵐ A × (B × (C × D))) volume volume :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        (MeasurableEquiv.prodAssoc.symm : B × (C × D) ≃ᵐ (B × C) × D))
      volume volume :=
    aux_measurePreserving_prodCongr _ _ (MeasurePreserving.id volume)
      volume_preserving_prodAssoc.symm
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : B × C ≃ᵐ C × B)
          (MeasurableEquiv.refl D))) volume volume := by
    apply aux_measurePreserving_prodCongr
    · exact MeasurePreserving.id volume
    · apply aux_measurePreserving_prodCongr
      · exact aux_volume_preserving_prod_swap (volume : Measure B) (volume : Measure C)
      · exact MeasurePreserving.id volume
  have h4 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      A × ((C × B) × D) ≃ᵐ (A × (C × B)) × D) volume volume :=
    volume_preserving_prodAssoc.symm
  have h5 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.prodAssoc.symm :
        A × (C × B) ≃ᵐ (A × C) × B) (MeasurableEquiv.refl D)) volume volume :=
    aux_measurePreserving_prodCongr _ _ volume_preserving_prodAssoc.symm
      (MeasurePreserving.id volume)
  have h6 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((A × C) × B) × D ≃ᵐ (A × C) × (B × D)) volume volume :=
    volume_preserving_prodAssoc
  change MeasurePreserving
    (MeasurableEquiv.prodAssoc ∘
      ((MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc.symm
        (MeasurableEquiv.refl D)) ∘
      (MeasurableEquiv.prodAssoc.symm ∘
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl D))) ∘
      ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl A)
        MeasurableEquiv.prodAssoc.symm) ∘ MeasurableEquiv.prodAssoc))))) volume volume
  exact h6.comp (h5.comp (h4.comp (h3.comp (h2.comp h1))))
end Auto
