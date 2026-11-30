-- Prove2me | Theorems.hex_26.hex_0c.Thm_Auto_aux_hMultiplier_seminorm_le_symmetricLMultiplierSum
-- name    : Auto.aux_hMultiplier_seminorm_le_symmetricLMultiplierSum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:05.145446+00:00
-- url     : https://prove2.me/theorems/260cabf0-eb6f-5cb0-bf30-62fc552f5eaa
-- title:
--   Auto: aux h Multiplier seminorm le symmetric LMultiplier Sum
-- statement:
--   The H-multiplier sandwich seminorm is bounded by the symmetric L-multiplier sum.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2969-L3041
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2969-L3041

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

theorem Auto.aux_hMultiplier_seminorm_le_symmetricLMultiplierSum {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) :
    kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
      (sandwichKernel γ (hMultiplier γ) i) ≤
      sumOverMultiplierIndexENNReal γ (fun ι =>
        kernelSequenceSeminorm n γ.k γ.one_le_k γ.k_le_n
          (sandwichKernel γ (lMultiplier γ ι) i)) := by sorry
