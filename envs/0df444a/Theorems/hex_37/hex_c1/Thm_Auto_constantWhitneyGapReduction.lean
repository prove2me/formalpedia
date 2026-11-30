-- Prove2me | Theorems.hex_37.hex_c1.Thm_Auto_constantWhitneyGapReduction
-- name    : Auto.constantWhitneyGapReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:22:57.087993+00:00
-- url     : https://prove2.me/theorems/37c1ea98-5106-5f8d-9c2b-e3d98d82a14d
-- title:
--   Auto: constant Whitney Gap Reduction
-- statement:
--   **Lemma (constant $C_{\text{induct positive terms - reduction variant, Whitney, with gap}}$).**
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney, with gap}}
--   <\tfrac{127}{128}2^{553}<2^{553}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitneyGap`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5474-L5548
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5474-L5548

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
set_option exponentiation.threshold 600

theorem Auto.constantWhitneyGapReduction {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitneyGap n <
      (127 / 128 : ℝ) * (2 : ℝ) ^ 553 := by sorry
