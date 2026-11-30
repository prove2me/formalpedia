-- Prove2me | Theorems.hex_0f.hex_a0.Thm_Scott1980_Neighborhood_diagFixed_myFoldCode
-- name    : Scott1980.Neighborhood.diagFixed_myFoldCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:19:35.89613+00:00
-- url     : https://prove2.me/theorems/0fa0ca06-09be-5763-a88b-262cd73c9b8e
-- title:
--   Neighborhood: diag Fixed my Fold Code
-- statement:
--   **Theorem 8.8(c), Part 2 of 6, headline invariant.** `myFoldCode qChar cons c` is `DiagFixed`
--   for *every* list-code `c` — no matter what garbage `c` decodes to, the fold only ever advances past
--   checked (`qChar`-witnessed, `V`-consistent) steps, so the output always lands back inside
--   `fixedNbhd a`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L188-L193
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88i.lean#L188-L193

import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)

theorem Scott1980.Neighborhood.diagFixed_myFoldCode {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (c : ℕ) :
    DiagFixed P a (myFoldCode P qChar cons c) := by sorry
