-- Prove2me | Theorems.hex_2a.hex_b1.Thm_Auto_aux_one_le_geometricDelta_rpow
-- name    : Auto.aux_one_le_geometricDelta_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:40:15.180523+00:00
-- url     : https://prove2.me/theorems/2ab1bda0-8ace-5ee7-9557-767467dae84b
-- title:
--   Auto: aux one le geometric Delta rpow
-- statement:
--   The geometric loss in the induction estimates is at least one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L742-L760
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L742-L760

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

theorem Auto.aux_one_le_geometricDelta_rpow {n k : ℕ} (_hk : 1 ≤ k) (hkn : k ≤ n)
    (γ : GeometricParameters n) :
    1 ≤ Real.rpow (geometricDelta γ : ℝ)
      (2 - (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 1)) := by sorry
