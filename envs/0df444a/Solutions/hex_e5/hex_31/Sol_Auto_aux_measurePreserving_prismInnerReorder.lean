-- Prove2me | solution 1 for Auto.aux_measurePreserving_prismInnerReorder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:52.422811+00:00
-- url     : https://prove2.me/submissions/8ccd1b36-8b48-44ce-a907-daf7ec5b5876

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
    MeasurePreserving (aux_prismInnerReorderEquiv k d) volume volume := by
  have h₁ : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm :
        RealVector d × (RealVector k × ℝ) ≃ᵐ (RealVector d × RealVector k) × ℝ)
      volume volume :=
    (volume_preserving_prodAssoc (α₁ := RealVector d) (β₁ := RealVector k)
      (γ₁ := ℝ)).symm
  have h₂ : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.prodComm : RealVector d × RealVector k ≃ᵐ
          RealVector k × RealVector d)
        (MeasurableEquiv.refl ℝ)) volume volume := by
    change MeasurePreserving
      (Prod.map (Prod.swap : RealVector d × RealVector k → RealVector k × RealVector d)
        (id : ℝ → ℝ)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (aux_volume_preserving_prod_swap
        (volume : Measure (RealVector d)) (volume : Measure (RealVector k))).prod
        (MeasurePreserving.id (volume : Measure ℝ))
  have h₃ : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (RealVector k × RealVector d) × ℝ ≃ᵐ RealVector k × (RealVector d × ℝ))
      volume volume :=
    volume_preserving_prodAssoc (α₁ := RealVector k) (β₁ := RealVector d) (γ₁ := ℝ)
  have h₄ : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k))
        (MeasurableEquiv.prodComm : RealVector d × ℝ ≃ᵐ ℝ × RealVector d)) volume volume := by
    change MeasurePreserving
      (Prod.map (id : RealVector k → RealVector k)
        (Prod.swap : RealVector d × ℝ → ℝ × RealVector d)) volume volume
    simpa only [Measure.volume_eq_prod] using
      (MeasurePreserving.id (volume : Measure (RealVector k))).prod
        (aux_volume_preserving_prod_swap
          (volume : Measure (RealVector d)) (volume : Measure ℝ))
  change MeasurePreserving
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (RealVector k))
      (MeasurableEquiv.prodComm : RealVector d × ℝ ≃ᵐ ℝ × RealVector d)) ∘
      (MeasurableEquiv.prodAssoc ∘
        ((MeasurableEquiv.prodCongr
          (MeasurableEquiv.prodComm : RealVector d × RealVector k ≃ᵐ
            RealVector k × RealVector d)
          (MeasurableEquiv.refl ℝ)) ∘ MeasurableEquiv.prodAssoc.symm))) volume volume
  exact h₄.comp (h₃.comp (h₂.comp h₁))
end Auto
