-- Prove2me | Theorems.hex_20.hex_5e.Thm_SumsDifferences_NonShannon_copy_step
-- name    : SumsDifferences.NonShannon.copy_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:18:14.385121+00:00
-- url     : https://prove2.me/theorems/205ea6d7-4c07-42c1-9686-d8e4355e3ba9
-- title:
--   Non Shannon: copy step
-- statement:
--   **The copy step** (Lemma 3.6), shared by `matus_ineq` and `companion_ineq`: for five
--   variables `a, b, c, d, z` (`v 0, …, v 4`) there is a new family on a finite probability space with
--   the same joint law of `(a, b, c, d)`, the same joint law of `(a, b, z)`, and with `z` conditionally
--   independent of `(c, d)` given `(a, b)`.  (It is `copyFam v` on the copy space over the key `(a, b)`.)
--
--   Source: https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L221-L235
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/MatusInequality.lean#L221-L235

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

theorem SumsDifferences.NonShannon.copy_step {ι : Type*} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin 5 → ι → G) :
    ∃ (s' : Finset (ι × ι)) (p' : ι × ι → ℝ) (v' : Fin 5 → ι × ι → G),
      (∀ q ∈ s', 0 ≤ p' q) ∧ ∑ q ∈ s', p' q = 1 ∧
      (∀ S : Finset (Fin 5), (4 : Fin 5) ∉ S → HS s' p' v' S = HS s p v S) ∧
      (∀ S : Finset (Fin 5), S ⊆ {0, 1, 4} → HS s' p' v' S = HS s p v S) ∧
      HS s' p' v' {0, 1, 2, 3, 4} + HS s' p' v' {0, 1}
        = HS s' p' v' {0, 1, 2, 3} + HS s' p' v' {0, 1, 4} := by sorry
