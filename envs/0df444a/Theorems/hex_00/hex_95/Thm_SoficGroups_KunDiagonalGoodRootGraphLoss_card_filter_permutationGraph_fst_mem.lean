-- Prove2me | Theorems.hex_00.hex_95.Thm_SoficGroups_KunDiagonalGoodRootGraphLoss_card_filter_permutationGraph_fst_mem
-- name    : SoficGroups.KunDiagonalGoodRootGraphLoss.card_filter_permutationGraph_fst_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:27.241177+00:00
-- url     : https://prove2.me/theorems/00955bbc-e9dc-436b-8b75-b71485d8224c
-- title:
--   SoficGroups.KunDiagonalGoodRootGraphLoss.card_filter_permutationGraph_fst_mem
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunDiagonalGoodRootGraphLoss
open scoped BigOperators symmDiff

theorem SoficGroups.KunDiagonalGoodRootGraphLoss.card_filter_permutationGraph_fst_mem {V : Type*}
    [Fintype V] [DecidableEq V]
    (p : Equiv.Perm V) (B : Finset V) :
    ((SoficGroups.permutationGraph p).filter
      fun z => z.1 ∈ B).card = B.card := by sorry
