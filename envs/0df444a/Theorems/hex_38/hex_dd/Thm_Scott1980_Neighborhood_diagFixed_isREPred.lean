-- Prove2me | Theorems.hex_38.hex_dd.Thm_Scott1980_Neighborhood_diagFixed_isREPred
-- name    : Scott1980.Neighborhood.diagFixed_isREPred
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:31.822054+00:00
-- url     : https://prove2.me/theorems/38ddc923-0d39-51b0-ad12-34073c989b34
-- title:
--   Neighborhood: diag Fixed is REPred
-- statement:
--   **`DiagFixed P a` is recursively enumerable, given `a` is a computable map.** Restrict
--   `IsComputableMap`'s two-variable relation `Xₙ a Xₘ` to the diagonal `n = m` via `REPred.comp`
--   against the primitive-recursive pairing `n ↦ Nat.pair n n`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L72-L78
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L72-L78

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.diagFixed_isREPred {P : ComputablePresentation V} {a : ApproximableMap V V}
    (ha : IsComputableMap P P a) : REPred (DiagFixed P a) := by sorry
