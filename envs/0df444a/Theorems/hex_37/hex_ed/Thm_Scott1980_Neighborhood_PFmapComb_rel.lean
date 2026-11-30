-- Prove2me | Theorems.hex_37.hex_ed.Thm_Scott1980_Neighborhood_PFmapComb_rel
-- name    : Scott1980.Neighborhood.PFmapComb_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:05.441378+00:00
-- url     : https://prove2.me/theorems/37ed63d8-fca7-5b50-9d6e-9eb6638089a5
-- title:
--   Neighborhood: PFmap Comb rel
-- statement:
--   The Neighborhood construction uses the PFmap Comb rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L439-L443
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L439-L443

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmapComb_rel {Φ : Set (ApproximableMap V W)}
    {Ψ : Set (ApproximableMap V.PowerDomain W.PowerDomain)} :
    (PFmapComb V W).rel Φ Ψ ↔
      (funSpace V W).mem Φ ∧ (funSpace V.PowerDomain W.PowerDomain).mem Ψ ∧
        ∀ f ∈ Φ, PFmap f ∈ Ψ := by sorry
