-- Prove2me | Theorems.hex_1b.hex_b8.Thm_MatchingPolytope_edmondsPolytope_eq
-- name    : MatchingPolytope.edmondsPolytope_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T23:28:00.620028+00:00
-- url     : https://prove2.me/theorems/1bb86703-53d8-40af-b86f-0bc5a9f8f761
-- title:
--   Matching Polytope: edmonds Polytope eq
-- statement:
--   The Matching Polytope construction uses the edmonds Polytope eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/PerfectMatchingPolytope.lean#L97-L108
-- source:
--   https://github.com/jtraverso/edmonds-matching-polytope/blob/6198b8314ac88a5638120fcf15d5b58c024caaab/MatchingPolytope/PerfectMatchingPolytope.lean#L97-L108

module
public import Definitions.hex_02.hex_3d.Def_MatchingPolytope_Defs
public import Definitions.hex_2e.hex_f2.Def_MatchingPolytope_Induction
public import Definitions.hex_dc.hex_d0.Def_MatchingPolytope_PerfectMatchingPolytope
set_option autoImplicit true
@[expose] public section
public section
open MatchingPolytope
open Finset Multi
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem MatchingPolytope.edmondsPolytope_eq [DecidableEq V] :
    edmondsPolytope G = Multi.Poly (edgeEnds G) univ univ := by sorry
