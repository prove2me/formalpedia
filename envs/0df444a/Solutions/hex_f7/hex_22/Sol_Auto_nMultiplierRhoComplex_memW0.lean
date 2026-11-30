-- Prove2me | solution 1 for Auto.nMultiplierRhoComplex_memW0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:49:43.895589+00:00
-- url     : https://prove2.me/submissions/325ed90d-d5fc-46b0-b4f3-a6cf0c0dc807

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_d1.hex_f4.Thm_Auto_aux_fourScaleGaussianRho_spaced_memW0
public import Theorems.hex_42.hex_13.Thm_Auto_aux_fourScaleGaussianRho_positive_memW0
public import Theorems.hex_c8.hex_78.Thm_Auto_aux_fourScaleGaussianRho_negative_memW0
public import Theorems.hex_ae.hex_f7.Thm_Auto_nMultiplierFourScaleExponent_memIco

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    MemW0 (nMultiplierRhoComplex γ hkn ι i j) := by
  have hnu : nMultiplierFourScaleExponent γ ∈ Set.Ico (-1 : ℝ) 0 :=
    nMultiplierFourScaleExponent_memIco γ
  unfold nMultiplierRhoComplex
  split_ifs with hzero hpositive
  · exact aux_fourScaleGaussianRho_spaced_memW0 (γ.scales i 1) (γ.scales_spaced i 1)
      (j + ι.1.2) _ hnu
  · exact aux_fourScaleGaussianRho_positive_memW0 (γ.scales i 1) (γ.scales_spaced i 1)
      (j + (geometricDelta γ : ℤ)) ι.1.1 _ hnu
  · simpa only [sub_add_cancel] using
      (aux_fourScaleGaussianRho_negative_memW0 (γ.scales i 1) (γ.scales_spaced i 1)
        (j - (geometricDelta γ : ℤ) - 1) ι.1.1 _ hnu)
end Auto
