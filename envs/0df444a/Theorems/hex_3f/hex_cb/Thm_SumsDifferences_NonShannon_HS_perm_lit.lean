-- Prove2me | Theorems.hex_3f.hex_cb.Thm_SumsDifferences_NonShannon_HS_perm_lit
-- name    : SumsDifferences.NonShannon.HS_perm_lit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:38:08.550006+00:00
-- url     : https://prove2.me/theorems/3fcba1d3-524d-4d27-b569-7a978c3a2993
-- title:
--   Non Shannon: HS perm lit
-- statement:
--   The Non Shannon construction uses the HS perm lit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L118-L121
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L118-L121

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

theorem SumsDifferences.NonShannon.HS_perm_lit {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (v : Fin n → ι → G) (σ : Equiv.Perm (Fin n)) {S S' : Finset (Fin n)}
    (h : S.map σ.toEmbedding = S') : HS s p (fun j => v (σ j)) S = HS s p v S' := by sorry
