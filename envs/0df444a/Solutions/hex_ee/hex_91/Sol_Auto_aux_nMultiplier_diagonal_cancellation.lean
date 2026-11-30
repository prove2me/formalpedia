-- Prove2me | solution 1 for Auto.aux_nMultiplier_diagonal_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:41:32.554372+00:00
-- url     : https://prove2.me/submissions/8b2668f2-16fa-42f3-89e1-dcb4f30e71b0

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_8d.hex_b5.Thm_Auto_aux_hMultiplier_diagonal_convolution_cancellation

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (x y : ℝ) :
    nMultiplier γ hkn ι i j (aux_diagonalShear (x, y)) =
      ∫ q : ℝ, hMultiplier γ i j (x + q, q) *
        (nMultiplierRho γ hkn ι i j (y - q) - nMultiplierRho γ hkn ι i j y) := by
  simpa [nMultiplier, aux_diagonalShear] using
    aux_hMultiplier_diagonal_convolution_cancellation
      (nMultiplierRho_memW0 γ hkn ι i j) γ i j x y y
end Auto
