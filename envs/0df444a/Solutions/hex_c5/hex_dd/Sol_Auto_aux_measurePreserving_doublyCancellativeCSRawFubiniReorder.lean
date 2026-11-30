-- Prove2me | solution 1 for Auto.aux_measurePreserving_doublyCancellativeCSRawFubiniReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:42:55.300446+00:00
-- url     : https://prove2.me/submissions/5ce6ee86-23f5-41c3-8d20-7b8d9b17edea

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap
public import Theorems.hex_1b.hex_34.Thm_Auto_aux_measurePreserving_singlyCancellativeCSFubiniReorder

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) :
    MeasurePreserving (aux_doublyCancellativeCSRawFubiniReorder k) volume volume := by
  let e1 : aux_doublyCancellativeCSRawBaseSpace k × ℝ ≃ᵐ
      (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ :=
    (aux_singlyCancellativeCSFubiniReorder (k + 1 + 1) (k + 1)).prodCongr
      (MeasurableEquiv.refl ℝ)
  let e2 :
      ((aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ) ≃ᵐ
      ((aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ) :=
    (MeasurableEquiv.prodAssoc :
      (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ ≃ᵐ
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × (ℝ × ℝ)).trans
      (((MeasurableEquiv.refl
        (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1))).prodCongr
          (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)).trans
        (MeasurableEquiv.prodAssoc.symm :
          aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × (ℝ × ℝ) ≃ᵐ
            (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ))
  have h1 : MeasurePreserving e1 volume volume := by
    change MeasurePreserving
      (Prod.map (aux_singlyCancellativeCSFubiniReorder (k + 1 + 1) (k + 1))
        (id : ℝ → ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (aux_measurePreserving_singlyCancellativeCSFubiniReorder (k + 1 + 1) (k + 1)).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  have h2a : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ ≃ᵐ
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × (ℝ × ℝ))
      volume volume := volume_preserving_prodAssoc
  have h2b : MeasurePreserving
      ((MeasurableEquiv.refl
        (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1))).prodCongr
          (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) →
        aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1))
        (Prod.swap : ℝ × ℝ → ℝ × ℝ)) volume volume
    simpa only [Measure.volume_eq_prod, id_eq] using
      (MeasurePreserving.id (volume : Measure
        (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1)))).prod
        (aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure ℝ))
  have h2c : MeasurePreserving (MeasurableEquiv.prodAssoc.symm :
      aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × (ℝ × ℝ) ≃ᵐ
        (aux_singlyCancellativeCSPairingSpace (k + 1 + 1) (k + 1) × ℝ) × ℝ)
      volume volume := volume_preserving_prodAssoc.symm
  have h2 : MeasurePreserving e2 volume volume := h2c.comp (h2b.comp h2a)
  have heq : aux_doublyCancellativeCSRawFubiniReorder k = e1.trans e2 := by
    apply MeasurableEquiv.ext
    funext p
    dsimp [e1, e2, aux_doublyCancellativeCSRawFubiniReorder]
    rfl
  rw [heq]
  exact h2.comp h1
end Auto
