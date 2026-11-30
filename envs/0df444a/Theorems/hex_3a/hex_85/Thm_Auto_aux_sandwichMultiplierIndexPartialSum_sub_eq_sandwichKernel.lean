-- Prove2me | Theorems.hex_3a.hex_85.Thm_Auto_aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel
-- name    : Auto.aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:56:19.29438+00:00
-- url     : https://prove2.me/theorems/3a858291-3af9-507e-a837-ca0c01881ce2
-- title:
--   Auto: aux sandwich Multiplier Index Partial Sum sub eq sandwich Kernel
-- statement:
--   The Auto construction uses the aux sandwich Multiplier Index Partial Sum sub eq sandwich Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2892-L2944
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L2892-L2944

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

theorem Auto.aux_sandwichMultiplierIndexPartialSum_sub_eq_sandwichKernel {n : ℕ}
    (γ : GeometricParameters n) (X : DoubleSequence γ.k)
    (Xι : MultiplierIndex γ → DoubleSequence γ.k)
    (i : Fin γ.k) (j : ℤ) (N : ℕ) :
    sandwichMultiplierIndexPartialSum γ Xι i j N - sandwichKernel γ X i j =
      sandwichKernel γ (multiplierIndexPartialDifference γ X Xι N) i j := by sorry
