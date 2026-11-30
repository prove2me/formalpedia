-- Prove2me | Theorems.hex_41.hex_c8.Thm_Auto_constantWhitneyReduction
-- name    : Auto.constantWhitneyReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:33.155923+00:00
-- url     : https://prove2.me/theorems/41c8fc13-fa1b-406a-832c-1b065d86598b
-- title:
--   Auto: constant Whitney Reduction
-- statement:
--   **Lemma (constant $C_{\text{induct positive terms - reduction variant, Whitney}}$).**
--
--   $$
--   C_{\text{induct positive terms - reduction variant, Whitney}}
--   <2^{557}.
--   $$
--
--   See also `Auto.inductPositiveTermsReductionWhitney`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5846-L5860
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5846-L5860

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

theorem Auto.constantWhitneyReduction {n : ℕ} (hn : 2 ≤ n) :
    C_inductPositiveTermsReductionWhitney n < (2 : ℝ) ^ 557 := by sorry
