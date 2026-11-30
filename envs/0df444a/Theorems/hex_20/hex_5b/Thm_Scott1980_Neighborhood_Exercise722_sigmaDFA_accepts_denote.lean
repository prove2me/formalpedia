-- Prove2me | Theorems.hex_20.hex_5b.Thm_Scott1980_Neighborhood_Exercise722_sigmaDFA_accepts_denote
-- name    : Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts_denote
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:36:49.461221+00:00
-- url     : https://prove2.me/theorems/205b8e0c-899a-5984-8dbe-75aa126afc63
-- title:
--   Exercise722: sigma DFA accepts denote
-- statement:
--   The Exercise722 construction uses the sigma DFA accepts denote property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L54-L55
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L54-L55

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts_denote : sigmaDFA.accepts = denote .sigma := by sorry
