-- Prove2me | Theorems.hex_2b.hex_2b.Thm_Scott1980_Neighborhood_Exercise722_singleDFA_accepts
-- name    : Scott1980.Neighborhood.Exercise722.singleDFA_accepts
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:51:44.977534+00:00
-- url     : https://prove2.me/theorems/2b2b68b7-2031-5292-835b-3765fc772dd7
-- title:
--   Exercise722: single DFA accepts
-- statement:
--   **The single-word DFA recognises exactly `{σ}`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L128-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722DFA.lean#L128-L144

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability

theorem Scott1980.Neighborhood.Exercise722.singleDFA_accepts (σ : List Bool) : (singleDFA σ).accepts = {σ} := by sorry
