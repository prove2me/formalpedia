-- Prove2me | Theorems.hex_32.hex_38.Thm_SumsDifferences_NonShannon_HS_eq
-- name    : SumsDifferences.NonShannon.HS_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:34.80407+00:00
-- url     : https://prove2.me/theorems/3238324c-b20b-4749-9aeb-a5c274a533f3
-- title:
--   Non Shannon: HS eq
-- statement:
--   The Non Shannon construction uses the HS eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L48-L49
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L48-L49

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

theorem SumsDifferences.NonShannon.HS_eq {n : ℕ} (s : Finset ι) (p : ι → ℝ) (v : Fin n → ι → G) (S : Finset (Fin n)) :
    HS s p v S = pushEntropy s p (tup v S) := by sorry
