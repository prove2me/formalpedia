-- Prove2me | Theorems.hex_2b.hex_99.Thm_Auto_aux_reductionBracket_card
-- name    : Auto.aux_reductionBracket_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:15.303893+00:00
-- url     : https://prove2.me/theorems/2b99ccfd-838a-5a25-9b2d-c3b458e744bb
-- title:
--   Auto: aux reduction Bracket card
-- statement:
--   There are at most eight labeled bracket slots per input scale triple.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3113-L3121
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3113-L3121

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

theorem Auto.aux_reductionBracket_card (D : ReductionData) :
    (D.triples.product Finset.univ : Finset (ReductionScaleTriple D.a × Fin 8)).card ≤
      C_increaseDataBracketDominationCard := by sorry
