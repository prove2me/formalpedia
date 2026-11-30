-- Prove2me | Theorems.hex_0d.hex_79.Thm_SumsDifferences_NonShannon_HS_comp_perm
-- name    : SumsDifferences.NonShannon.HS_comp_perm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:37:44.053053+00:00
-- url     : https://prove2.me/theorems/0d79e491-6e19-4c72-ab41-9f1c113c9f20
-- title:
--   Non Shannon: HS comp perm
-- statement:
--   Relabelling the family by a permutation.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L106-L116
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L106-L116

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

theorem SumsDifferences.NonShannon.HS_comp_perm {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    HS s p (fun j => v (σ j)) S = HS s p v (S.map σ.toEmbedding) := by sorry
