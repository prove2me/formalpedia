-- Prove2me | Theorems.hex_0f.hex_1c.Thm_Auto_aux_augmentedLast_sandwich_eq_tensorSquareExtension
-- name    : Auto.aux_augmentedLast_sandwich_eq_tensorSquareExtension
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:39:57.993296+00:00
-- url     : https://prove2.me/theorems/0f1c772d-d13a-52eb-9bdf-f44cbc7924e7
-- title:
--   Auto: aux augmented Last sandwich eq tensor Square Extension
-- statement:
--   The terminal sandwich of the augmented parameters has the required tensor-extension form.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L414-L494
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L414-L494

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

theorem Auto.aux_augmentedLast_sandwich_eq_tensorSquareExtension
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    sandwichKernel (aux_augmentedIncreaseParameters γ i ι w b hb m)
      (aux_sMultiplierTensorSquare (aux_augmentedIncreaseParameters γ i ι w b hb m))
      (Fin.last γ.k) j =
    tensorSquareExtension (γ.k + 1) (by omega) (Fin.last γ.k)
      (aux_augmentedLastBaseKernel γ i ι w b m j)
      (sigmaMultiplier γ ι i j) := by sorry
