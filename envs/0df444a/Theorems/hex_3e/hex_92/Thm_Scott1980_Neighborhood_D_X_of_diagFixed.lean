-- Prove2me | Theorems.hex_3e.hex_92.Thm_Scott1980_Neighborhood_D_X_of_diagFixed
-- name    : Scott1980.Neighborhood.D_X_of_diagFixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:19:44.23016+00:00
-- url     : https://prove2.me/theorems/3e92f87d-6e6d-5435-968f-578976bcafda
-- title:
--   Neighborhood: D X of diag Fixed
-- statement:
--   **The reusable core of the surjectivity argument.** Any `V`-neighbourhood `P.X m` already
--   known to be `DiagFixed` (regardless of whether `m` itself is `myFoldCode`'s output) is `D_X qChar
--   cons c` for some list-code `c`: the singleton-list code witnessing `m` together with Part 1's
--   `qChar`-witness for it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L69-L95
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L69-L95

import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_of_diagFixed {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m)
    {m : ℕ} (hm : DiagFixed P a m) : ∃ c, D_X P qChar cons c = P.X m := by sorry
