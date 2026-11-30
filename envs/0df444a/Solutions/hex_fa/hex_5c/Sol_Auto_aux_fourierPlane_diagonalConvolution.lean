-- Prove2me | solution 1 for Auto.aux_fourierPlane_diagonalConvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:18.362247+00:00
-- url     : https://prove2.me/submissions/04d82a7a-e28e-4cf6-8f06-aae9bebb4999

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_79.hex_d0.Thm_Auto_aux_fourierPlaneComplex_diagonalConvolution
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (F : RealPlane → ℝ) (ρ : ℝ → ℝ) (hF : MemW0 F) (hρ : MemW0 ρ)
    (ξ : RealPlane) :
    aux_fourierPlane (fun v => ∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p) ξ =
      aux_fourierPlane F ξ * aux_fourierReal ρ (ξ.1 + ξ.2) := by
  have hcomplex := aux_fourierPlaneComplex_diagonalConvolution
    (fun v : RealPlane => (F v : ℂ)) (fun p : ℝ => (ρ p : ℂ))
    (Complex.continuous_ofReal.comp hF.1)
      (Auto.aux_memW0_integrable_of_addHaar hF).ofReal
    (Complex.continuous_ofReal.comp hρ.1)
      (Auto.aux_memW0_integrable_of_addHaar hρ).ofReal ξ
  have hconv (v : RealPlane) :
      ((∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p : ℝ) : ℂ) =
        ∫ p : ℝ, (F (v.1 - p, v.2 - p) : ℂ) * (ρ p : ℂ) := by
    calc
      ((∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p : ℝ) : ℂ) =
          ∫ p : ℝ, ((F (v.1 - p, v.2 - p) * ρ p : ℝ) : ℂ) :=
            (integral_ofReal (𝕜 := ℂ) (μ := volume)
              (f := fun p : ℝ => F (v.1 - p, v.2 - p) * ρ p)).symm
      _ = ∫ p : ℝ, (F (v.1 - p, v.2 - p) : ℂ) * (ρ p : ℂ) := by
        apply integral_congr_ae
        filter_upwards [] with p
        exact Complex.ofReal_mul _ _
  calc
    aux_fourierPlane (fun v => ∫ p : ℝ, F (v.1 - p, v.2 - p) * ρ p) ξ =
        aux_fourierPlaneComplex (fun v => ∫ p : ℝ,
          (F (v.1 - p, v.2 - p) : ℂ) * (ρ p : ℂ)) ξ := by
            unfold aux_fourierPlane aux_fourierPlaneComplex
            apply integral_congr_ae
            filter_upwards [] with v
            rw [hconv]
    _ = aux_fourierPlaneComplex (fun v : RealPlane => (F v : ℂ)) ξ *
        aux_fourierRealComplex (fun p : ℝ => (ρ p : ℂ)) (ξ.1 + ξ.2) := hcomplex
    _ = aux_fourierPlane F ξ * aux_fourierReal ρ (ξ.1 + ξ.2) := by rfl
end Auto
