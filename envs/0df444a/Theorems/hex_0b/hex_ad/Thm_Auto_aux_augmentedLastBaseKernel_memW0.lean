-- Prove2me | Theorems.hex_0b.hex_ad.Thm_Auto_aux_augmentedLastBaseKernel_memW0
-- name    : Auto.aux_augmentedLastBaseKernel_memW0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:28:58.064001+00:00
-- url     : https://prove2.me/theorems/0baddb91-ac42-5632-b319-2e343cb52cd2
-- title:
--   Auto: aux augmented Last Base Kernel mem W0
-- statement:
--   The Gaussian product preceding the terminal sigma factor is Wiener.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L368-L394
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L368-L394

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

theorem Auto.aux_augmentedLastBaseKernel_memW0
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ) :
    MemW0 (aux_augmentedLastBaseKernel γ i ι w b m j) := by sorry
