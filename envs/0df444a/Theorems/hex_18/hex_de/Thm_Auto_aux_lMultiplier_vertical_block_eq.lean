-- Prove2me | Theorems.hex_18.hex_de.Thm_Auto_aux_lMultiplier_vertical_block_eq
-- name    : Auto.aux_lMultiplier_vertical_block_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:53:07.049757+00:00
-- url     : https://prove2.me/theorems/18de43c0-c92f-5bad-8281-3ad144c6e2a3
-- title:
--   Auto: aux l Multiplier vertical block eq
-- statement:
--   The Auto construction uses the aux l Multiplier vertical block eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2669-L2706
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2669-L2706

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

theorem Auto.aux_lMultiplier_vertical_block_eq {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (j : ℤ) :
    ∑ x ∈ aux_lMultiplierVerticalIndices (geometricDelta γ), aux_lMultiplierTerm γ i j x =
      lMultiplierAtScale γ (γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) i j -
      lMultiplierAtScale γ (γ.scales i 1 (j + (geometricDelta γ : ℤ))) i j := by sorry
