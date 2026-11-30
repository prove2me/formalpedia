-- Prove2me | Theorems.hex_26.hex_8e.Thm_Scott1980_Neighborhood_Exercise722_InS_denote_of_nonempty
-- name    : Scott1980.Neighborhood.Exercise722.InS_denote_of_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:02:11.469546+00:00
-- url     : https://prove2.me/theorems/268e3d0b-b3f1-5bbc-8b06-97104d10c3a6
-- title:
--   Exercise722: In S denote of nonempty
-- statement:
--   **Soundness.** A *non-empty* denotation is a member of `S`. (Non-emptiness is needed only for the
--   intersection generator, where `InS.inter` demands it; it propagates down to subterms because
--   `concat`/`∩` are non-empty only when their parts are.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L141-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Regular.lean#L141-L152

import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.InS_denote_of_nonempty : ∀ {e : SExpr}, (denote e).Nonempty → InS (denote e)
  := by sorry
