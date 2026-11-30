-- Prove2me | Theorems.hex_15.hex_1f.Thm_Cage87_mem_branch_three
-- name    : Cage87.mem_branch_three
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-20T20:26:42.297702+00:00
-- url     : https://prove2.me/theorems/151fa1d3-aac6-4cb6-b706-05c829891aed
-- title:
--   Cage87: mem branch three
-- statement:
--   The Cage87 construction uses the mem branch three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/arhancanli/quantavane-cage-8-7/blob/593719d9713eaf81f23e2364e973824ac208bbc4/Cage87/Bridge.lean#L158-L162
-- source:
--   https://github.com/arhancanli/quantavane-cage-8-7/blob/593719d9713eaf81f23e2364e973824ac208bbc4/Cage87/Bridge.lean#L158-L162

module
public import Definitions.hex_11.hex_1c.Def_Cage87_Check
public import Definitions.hex_7f.hex_78.Def_Cage87_Data
public import Definitions.hex_31.hex_77.Def_Cage87_Chunks
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Tactic.IntervalCases
public import Definitions.hex_fd.hex_14.Def_Cage87_Bridge
set_option autoImplicit true
@[expose] public section
public section
open Cage87
open SimpleGraph

theorem Cage87.mem_branch_three {v x y z : Nat} (hy : y ∈ nb adj x) (hyv : y ≠ v) (hz : z ∈ nb adj y)
    (hzx : z ≠ x) : z ∈ branch adj v x := by sorry
