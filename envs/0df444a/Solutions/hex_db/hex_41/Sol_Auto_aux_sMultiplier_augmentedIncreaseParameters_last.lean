-- Prove2me | solution 1 for Auto.aux_sMultiplier_augmentedIncreaseParameters_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:25:22.942972+00:00
-- url     : https://prove2.me/submissions/8d3e8de3-b4a7-4e29-a565-a1a364c9914f

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Theorems.hex_5d.hex_29.Thm_Auto_aux_sigmaMultiplier_eq_sigmaScale
public import Theorems.hex_33.hex_23.Thm_Auto_aux_sqrt_sigmaScalePair
public import Theorems.hex_30.hex_48.Thm_Auto_aux_augmentedIncreaseParameters_orientation_last
public import Theorems.hex_d1.hex_88.Thm_Auto_aux_augmentedIncreaseParameters_scales_last

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    {hkn : γ.k ≤ n - 1} (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C) (b : ℕ) (hb : b ∈ w.B)
    (m : Fin 2 → ℕ) (j : ℤ) :
    sMultiplier (aux_augmentedIncreaseParameters γ i ι w b hb m) (Fin.last γ.k) j =
      sigmaMultiplier γ ι i j := by
  rw [aux_sigmaMultiplier_eq_sigmaScale]
  funext x
  unfold sMultiplier
  rw [dif_pos (aux_augmentedIncreaseParameters_orientation_last γ i ι w b hb m)]
  unfold squareRootGaussianDifference
  simp_rw [aux_augmentedIncreaseParameters_scales_last]
  simp_rw [aux_sqrt_sigmaScalePair]
end Auto
