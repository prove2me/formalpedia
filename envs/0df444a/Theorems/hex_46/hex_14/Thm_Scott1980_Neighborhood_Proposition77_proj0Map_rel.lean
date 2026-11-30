-- Prove2me | Theorems.hex_46.hex_14.Thm_Scott1980_Neighborhood_Proposition77_proj0Map_rel
-- name    : Scott1980.Neighborhood.Proposition77.proj0Map_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:19:53.687134+00:00
-- url     : https://prove2.me/theorems/4614a525-6227-53d8-8954-32bd2152ebf6
-- title:
--   Proposition77: proj0 Map rel
-- statement:
--   The Proposition77 construction uses the proj0 Map rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L153-L155
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L153-L155

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj0Map_rel {W Z : Set (List Bool × α)} :
    (proj0Map hD).rel W Z ↔
      MemS D W ∧ MemS D Z ∧ (Z = Gamma D ∨ ∃ Pp Qq, W = embPair Pp Qq ∧ Pp ⊆ Z) := by sorry
