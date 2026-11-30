-- Prove2me | Theorems.hex_42.hex_67.Thm_Auto_constantIncreaseDataBracketDomination
-- name    : Auto.constantIncreaseDataBracketDomination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:11.612379+00:00
-- url     : https://prove2.me/theorems/4267340a-1a2c-57a8-abe6-eaaae8f59bb2
-- title:
--   Auto: constant Increase Data Bracket Domination
-- statement:
--   **Lemma (constant $C_{\text{bracket domination - reduction variant},1}$).**
--
--   $$
--   C_{\text{bracket domination - reduction variant},1}
--   <\tfrac35 2^{76}<2^{76}.
--   $$
--
--   See also `Auto.increaseDataBracketDomination`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5084-L5092
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L5084-L5092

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

theorem Auto.constantIncreaseDataBracketDomination :
    C_increaseDataBracketDomination < (3 / 5 : ℝ) * (2 : ℝ) ^ (76 : ℕ) := by sorry
