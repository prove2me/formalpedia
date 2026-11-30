-- Prove2me | Theorems.hex_25.hex_99.Thm_Auto_aux_nMultiplier_caseOne_cancellation
-- name    : Auto.aux_nMultiplier_caseOne_cancellation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:16:56.727224+00:00
-- url     : https://prove2.me/theorems/2599b815-6964-5099-b61c-407ad463572e
-- title:
--   Auto: aux n Multiplier case One cancellation
-- statement:
--   The positive-band cancellation identity in the rotated coordinates used by the first
--   Gaussian-domination case.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4976-L5007
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L4976-L5007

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

theorem Auto.aux_nMultiplier_caseOne_cancellation {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (w₀ w₁ : ℝ) :
    nMultiplier γ hkn ι i j (w₀ - w₁, w₀ + w₁) =
      ∫ p : ℝ, (nMultiplierRho γ hkn ι i j (w₀ + p) -
        nMultiplierRho γ hkn ι i j w₀) * hMultiplier γ i j (-w₁ - p, w₁ - p) := by sorry
