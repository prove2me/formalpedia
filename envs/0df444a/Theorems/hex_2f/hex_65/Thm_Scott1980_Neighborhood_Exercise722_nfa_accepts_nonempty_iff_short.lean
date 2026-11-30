-- Prove2me | Theorems.hex_2f.hex_65.Thm_Scott1980_Neighborhood_Exercise722_nfa_accepts_nonempty_iff_short
-- name    : Scott1980.Neighborhood.Exercise722.nfa_accepts_nonempty_iff_short
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:18.619001+00:00
-- url     : https://prove2.me/theorems/2f651984-80ab-5a80-b197-699654c4671a
-- title:
--   Exercise722: nfa accepts nonempty iff short
-- statement:
--   The Exercise722 construction uses the nfa accepts nonempty iff short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L383-L392
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L383-L392

import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable {σ : Type}
variable {σ : Type} [Fintype σ] {M : NFA Bool σ}

theorem Scott1980.Neighborhood.Exercise722.nfa_accepts_nonempty_iff_short :
    M.accepts.Nonempty ↔ ∃ w, w ∈ wordsUpTo (Fintype.card σ) ∧ w ∈ M.accepts := by sorry
