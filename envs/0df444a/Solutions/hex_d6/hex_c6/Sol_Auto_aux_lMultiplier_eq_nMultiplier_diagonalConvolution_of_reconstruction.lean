-- Prove2me | solution 1 for Auto.aux_lMultiplier_eq_nMultiplier_diagonalConvolution_of_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:58:08.668645+00:00
-- url     : https://prove2.me/submissions/f3c4672e-9e6a-435f-9844-0f68cebbab31

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0
public import Theorems.hex_ec.hex_4a.Thm_Auto_aux_diagonalConvolution_assoc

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
    (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) (v : RealPlane)
    (kappa bump : ℝ → ℝ) (hkappa : MemW0 kappa)
    (hL : lMultiplier γ ι i j v =
      ∫ r : ℝ, hMultiplier γ i j (v.1 - r, v.2 - r) * bump r)
    (hrecon : realConvolution (nMultiplierRho γ hkn ι i j) kappa = bump) :
    lMultiplier γ ι i j v =
      ∫ p : ℝ, nMultiplier γ hkn ι i j (v.1 - p, v.2 - p) * kappa p := by
  rw [hL]
  unfold nMultiplier
  rw [aux_diagonalConvolution_assoc (hMultiplier γ i j)
    (nMultiplierRho γ hkn ι i j) kappa
    (hMultiplier_memDoubleSequence γ i j) (nMultiplierRho_memW0 γ hkn ι i j) hkappa v,
    hrecon]
end Auto
