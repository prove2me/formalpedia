-- Prove2me | Theorems.hex_30.hex_de.Thm_Scott1980_Neighborhood_atomUCode_disjoint_YseqCode_of_posTwin_empty
-- name    : Scott1980.Neighborhood.atomUCode_disjoint_YseqCode_of_posTwin_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:01:33.51312+00:00
-- url     : https://prove2.me/theorems/30de520b-c81f-575e-94a5-178834c5d646
-- title:
--   Neighborhood: atom UCode disjoint Yseq Code of pos Twin empty
-- statement:
--   **General exclusion lemma**: if a bit-source `k'` is non-junk at depth `n`, and its own
--   canonical "positive twin" at depth `n + 1` (same bits below `n`, forcing bit `n` to `true`) is
--   junk, then `k'`'s own depth-`n` atom is disjoint from `YseqCode`'s entire union — no genuine
--   (non-junk) depth-`(n+1)` atom in the union can leak a point into it, whether that atom *is* `k'`'s
--   own excluded twin (immediate contradiction) or some *other* twin `i ≠ j` (disjoint at depth `n` by
--   `atomUCode_disjoint`, since distinct bit-sources below `2ⁿ` always disagree somewhere below `n`,
--   `eq_of_deltaOf_agree_of_lt_two_pow`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1058-L1086
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L1058-L1086

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_disjoint_YseqCode_of_posTwin_empty {n k' : ℕ} (hk' : atomUEmpty P n k' = 0)
    (hjunk : atomUEmpty P (n + 1) (k' % 2 ^ n + 2 ^ n) = 1) :
    UX (atomUCode P n k') ∩ UX (YseqCode P n) = ∅ := by sorry
