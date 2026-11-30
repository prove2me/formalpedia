-- Prove2me | Theorems.hex_09.hex_87.Thm_Auto_aux_augmentedLastBaseKernel_nonneg
-- name    : Auto.aux_augmentedLastBaseKernel_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:29:02.697441+00:00
-- url     : https://prove2.me/theorems/09874a4e-406d-55c8-99a0-2d02ded9dc99
-- title:
--   Auto: aux augmented Last Base Kernel nonneg
-- statement:
--   The Gaussian product preceding the terminal sigma factor is nonnegative.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L397-L411
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L397-L411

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

theorem Auto.aux_augmentedLastBaseKernel_nonneg
    {n : ℕ} (γ : GeometricParameters n) {hkn : γ.k ≤ n - 1}
    (i : Fin γ.k) (ι : MultiplierIndex γ) {C : ℝ}
    (w : aux_GaussianDominationWitness γ hkn i ι C)
    (b : ℕ) (hb : b ∈ w.B) (m : Fin 2 → ℕ) (j : ℤ)
    (x : RealVector γ.k × RealVector γ.k) :
    0 ≤ aux_augmentedLastBaseKernel γ i ι w b m j x := by sorry
