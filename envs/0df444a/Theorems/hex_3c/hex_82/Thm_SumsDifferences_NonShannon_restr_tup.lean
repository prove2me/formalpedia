-- Prove2me | Theorems.hex_3c.hex_82.Thm_SumsDifferences_NonShannon_restr_tup
-- name    : SumsDifferences.NonShannon.restr_tup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:59:16.057851+00:00
-- url     : https://prove2.me/theorems/3c82cb02-fef2-48b4-9af8-a1c86e6607cc
-- title:
--   Non Shannon: restr tup
-- statement:
--   The Non Shannon construction uses the restr tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L56-L59
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L56-L59

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
omit [DecidableEq G]

theorem SumsDifferences.NonShannon.restr_tup {n : ℕ} (v : Fin n → ι → G) {S T : Finset (Fin n)} (h : S ⊆ T) (i : ι) :
    restr S (tup v T i) = tup v S i := by sorry
