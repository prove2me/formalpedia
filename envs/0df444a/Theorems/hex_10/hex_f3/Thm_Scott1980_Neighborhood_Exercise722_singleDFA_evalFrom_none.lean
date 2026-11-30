-- Prove2me | Theorems.hex_10.hex_f3.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_evalFrom_none
-- name    : Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:50:52.895144+00:00
-- url     : https://prove2.me/theorems/10f39781-d4b8-55a9-bce1-4a07373491f0
-- title:
--   Exercise722: single DFA eval From none
-- statement:
--   The dead state `none` is a sink.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L75-L79
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L75-L79

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.singleDFA_evalFrom_none (σ : List Bool) (w : List Bool) :
    (singleDFA σ).evalFrom none w = none := by sorry
