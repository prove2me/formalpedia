-- Prove2me | Theorems.hex_25.hex_a2.Thm_Auto_aux_aToLambda_indexPerm_zero
-- name    : Auto.aux_aToLambda.indexPerm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:07:01.039792+00:00
-- url     : https://prove2.me/theorems/25a2ebca-0f33-4a8b-b82f-7d1b90f08100
-- title:
--   aux a To Lambda: index Perm zero
-- statement:
--   The aux a To Lambda construction uses the index Perm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L186-L188
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/AToLambda.lean#L186-L188

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}

theorem Auto.aux_aToLambda.indexPerm_zero (d : ℕ) (i : Fin (d + 1)) :
    indexPerm d i 0 = i := by sorry
