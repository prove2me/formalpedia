-- Prove2me | Theorems.hex_08.hex_ae.Thm_Auto_constantIncreaseDataReduction
-- name    : Auto.constantIncreaseDataReduction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:04.366133+00:00
-- url     : https://prove2.me/theorems/08aeaed2-f189-594b-8e7d-0fb8b99ffa2e
-- title:
--   Auto: constant Increase Data Reduction
-- statement:
--   **Lemma (constant $C_{\text{increase data - reduction variant}}$).**
--
--   $$
--   C_{\text{increase data - reduction variant}}
--   <\tfrac{31}{32}2^{477}<2^{477}.
--   $$
--
--   See also `Auto.increaseDataReduction`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7285-L7380
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L7285-L7380

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.constantIncreaseDataReduction :
    C_increaseDataReduction < (31 / 32 : ℝ) * (2 : ℝ) ^ (477 : ℕ) := by sorry
