-- Prove2me | Theorems.hex_04.hex_64.Thm_Scott1980_Neighborhood_Example62Regular_treeLang_injective
-- name    : Scott1980.Neighborhood.Example62Regular.treeLang_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:30.064273+00:00
-- url     : https://prove2.me/theorems/04641faa-de72-4eb7-be5d-3a9000179142
-- title:
--   Example62 Regular: tree Lang injective
-- statement:
--   The label function recovers the tree from its language, so `treeLang` is **one-one**: two trees
--   with the same language are the same tree (a node's `±` label is recorded by whether its selector is
--   in the language).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L107-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L107-L112

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.treeLang_injective : Function.Injective (treeLang (n := n)) := by sorry
