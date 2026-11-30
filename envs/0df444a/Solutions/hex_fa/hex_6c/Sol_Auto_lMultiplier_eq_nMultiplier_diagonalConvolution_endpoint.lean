-- Prove2me | solution 1 for Auto.lMultiplier_eq_nMultiplier_diagonalConvolution_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:08:10.143795+00:00
-- url     : https://prove2.me/submissions/716f3b51-6160-4ed0-9939-c1bf9983837c

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_6d.hex_59.Thm_Auto_sigmaMultiplier_memW0
public import Theorems.hex_9d.hex_99.Thm_Auto_aux_realConvolution_nRho_sigmaSq_vertical_eq
public import Theorems.hex_06.hex_60.Thm_Auto_aux_realConvolution_nRho_sigmaSq_positive_eq
public import Theorems.hex_e3.hex_ab.Thm_Auto_aux_realConvolution_nRho_sigmaSq_negative_eq
public import Theorems.hex_d6.hex_c6.Thm_Auto_aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
public import Theorems.hex_ab.hex_8c.Thm_Auto_aux_realConvolution_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    {n : ℕ} (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1)
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (hk : ¬ γ.k < n - 1) :
    lMultiplier γ ι i j = fun v =>
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) *
        realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j) p := by
  funext v
  by_cases hzero : ι.1.1 = 0
  · exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
      γ hkn ι i j v
      (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))
      (fun x => standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) x -
        standardBumpRescale (γ.scales i 1 (j + ι.1.2)) x)
      (aux_realConvolution_memW0 _ _ (sigmaMultiplier_memW0 γ ι i j)
        (sigmaMultiplier_memW0 γ ι i j))
      (by simp [lMultiplier, hzero])
      (aux_realConvolution_nRho_sigmaSq_vertical_eq γ hkn ι i j hzero hk)
  · by_cases hpositive : 0 < ι.1.1
    · exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
        γ hkn ι i j v
        (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))
        (fun x => standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) x -
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) x)
        (aux_realConvolution_memW0 _ _ (sigmaMultiplier_memW0 γ ι i j)
          (sigmaMultiplier_memW0 γ ι i j))
        (by simp [lMultiplier, hzero, hpositive])
        (aux_realConvolution_nRho_sigmaSq_positive_eq γ hkn ι i j hzero hpositive hk)
    · have hnegative : ι.1.1 < 0 := by omega
      exact aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
        γ hkn ι i j v
        (realConvolution (sigmaMultiplier γ ι i j) (sigmaMultiplier γ ι i j))
        (fun x => standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x -
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) x)
        (aux_realConvolution_memW0 _ _ (sigmaMultiplier_memW0 γ ι i j)
          (sigmaMultiplier_memW0 γ ι i j))
        (by simp [lMultiplier, hzero, hpositive])
        (aux_realConvolution_nRho_sigmaSq_negative_eq γ hkn ι i j hzero hnegative hk)
end Auto
