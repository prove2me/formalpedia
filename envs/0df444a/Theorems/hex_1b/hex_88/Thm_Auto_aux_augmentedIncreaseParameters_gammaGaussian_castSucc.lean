-- Prove2me | Theorems.hex_1b.hex_88.Thm_Auto_aux_augmentedIncreaseParameters_gammaGaussian_castSucc
-- name    : Auto.aux_augmentedIncreaseParameters_gammaGaussian_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:50.883377+00:00
-- url     : https://prove2.me/theorems/1b88ee88-b484-5e60-ae17-1646c4d6bfe0
-- title:
--   Auto: aux augmented Increase Parameters gamma Gaussian cast Succ
-- statement:
--   The old-coordinate Gaussian factors of the augmented parameters.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L304-L322
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L304-L322

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section

theorem Auto.aux_augmentedIncreaseParameters_gammaGaussian_castSucc {n : ℕ}
    (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ)
    (hb : b ∈ w.B) (m : Fin 2 → ℕ) (q : Fin γ.k) (j : ℤ) (v : RealPlane) :
    gammaGaussian (aux_augmentedIncreaseParameters γ i ι w b hb m) q.castSucc j v =
      if q < i then gammaGaussian γ q j v
      else if q = i then
        aux_dominatingGaussianTerm (w.scales b m) (w.orientation b) j v
      else gammaGaussian γ q (j - 1) v := by sorry
