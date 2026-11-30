-- Prove2me | Theorems.hex_32.hex_7e.Thm_Scott1980_Neighborhood_Proposition77_proj0_isComputable
-- name    : Scott1980.Neighborhood.Proposition77.proj0_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:58.863702+00:00
-- url     : https://prove2.me/theorems/327effa1-2fb8-40e7-a292-ce6b9fe64701
-- title:
--   Proposition77: proj0 is Computable
-- statement:
--   **Proposition 7.7 (Scott 1981, PRG-19) — `proj₀` is computable.**
--   `V_m proj₀ V_k ↔ k = 0 ∨ (m even, m ≠ 0, V_{p(m/2-1)} ⊆ V_k)`: a disjunction of the equality and
--   inclusion deciders with primitive-recursive parity/child reindexings, hence r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L204-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L204-L221

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj0_isComputable (P : ComputablePresentation D) :
    IsComputableMap (dsharpPresentation P hD) (dsharpPresentation P hD) (proj0Map hD) := by sorry
