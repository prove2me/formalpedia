-- Prove2me | Theorems.hex_0a.hex_35.Thm_Auto_aux_sMultiplier_tensor_fourier_diagonal
-- name    : Auto.aux_sMultiplier_tensor_fourier_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:41:25.861128+00:00
-- url     : https://prove2.me/theorems/0a354905-982b-5a1e-8027-80b52f7e8cba
-- title:
--   Auto: aux s Multiplier tensor fourier diagonal
-- statement:
--   The tensor square of the $s$ multiplier has the corresponding Gaussian difference.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1533-L1553
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L1533-L1553

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_sMultiplier_tensor_fourier_diagonal {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) (ξ : ℝ) :
    aux_fourierPlane (fun v : RealPlane =>
      sMultiplier γ i j v.1 * sMultiplier γ i j v.2) (ξ, -ξ) =
      if _h : γ.orientation i = 0 then
        (Auto.gaussian
          (Real.sqrt ((γ.scales i 0 (j - 1)) ^ 2 + (γ.scales i 1 (j - 1)) ^ 2) * ξ) -
          Auto.gaussian
            (Real.sqrt ((γ.scales i 0 j) ^ 2 + (γ.scales i 1 j) ^ 2) * ξ) : ℂ)
      else
        (Auto.gaussian
          (Real.sqrt 2 * γ.scales i 1 (j - 1) * ξ) -
          Auto.gaussian
            (Real.sqrt 2 * γ.scales i 1 j * ξ) : ℂ) := by sorry
