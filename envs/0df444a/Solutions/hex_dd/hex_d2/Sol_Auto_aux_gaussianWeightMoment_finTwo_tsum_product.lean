-- Prove2me | solution 1 for Auto.aux_gaussianWeightMoment_finTwo_tsum_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:15:44.191822+00:00
-- url     : https://prove2.me/submissions/6078ab1c-59fa-4b84-8b41-a65a43abe5e4

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_a6.hex_41.Thm_Auto_aux_summable_finTwo_product

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution {f₀ f₁ : ℕ → ℝ}
    (h₀nonneg : ∀ a, 0 ≤ f₀ a) (h₁nonneg : ∀ a, 0 ≤ f₁ a)
    (h₀ : Summable f₀) (h₁ : Summable f₁) :
    (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
      ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₁ (m 1) := by
  have hprod : Summable (fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1)) :=
    aux_summable_finTwo_product h₀nonneg h₁nonneg h₀ h₁
  have hprodPair : Summable (fun z : ℕ × ℕ => f₀ z.1 * f₁ z.2) := by
    refine (aux_finTwoNatEquivProd.symm.summable_iff
      (f := fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1))).mpr ?_
    exact hprod
  calc
    (∑' a : ℕ, f₀ a) * (∑' a : ℕ, f₁ a) =
        ∑' z : ℕ × ℕ, f₀ z.1 * f₁ z.2 := h₀.tsum_mul_tsum h₁ hprodPair
    _ = ∑' m : Fin 2 → ℕ, f₀ (m 0) * f₁ (m 1) := by
      simpa [aux_finTwoNatEquivProd] using
        (aux_finTwoNatEquivProd.symm.tsum_eq
          (fun m : Fin 2 → ℕ => f₀ (m 0) * f₁ (m 1)))
end Auto
