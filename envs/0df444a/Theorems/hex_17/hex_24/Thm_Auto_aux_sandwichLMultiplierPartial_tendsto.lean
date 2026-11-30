-- Prove2me | Theorems.hex_17.hex_24.Thm_Auto_aux_sandwichLMultiplierPartial_tendsto
-- name    : Auto.aux_sandwichLMultiplierPartial_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:03.105169+00:00
-- url     : https://prove2.me/theorems/17247433-152a-5043-a5ea-17b55e8e6df8
-- title:
--   Auto: aux sandwich LMultiplier Partial tendsto
-- statement:
--   The symmetric partial sums of the sandwiched L multipliers converge in `L¹`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2881-L2896
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MainInduction.lean#L2881-L2896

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

theorem Auto.aux_sandwichLMultiplierPartial_tendsto {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    Tendsto (fun N : ℕ =>
      eLpNorm (sandwichMultiplierIndexPartialSum γ (lMultiplier γ) i j N -
        sandwichKernel γ (hMultiplier γ) i j) 1 volume) atTop (nhds 0) := by sorry
