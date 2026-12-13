-- Prove2me | Theorems.hex_47.hex_4a.Thm_MindUploadOpen_SimplicialLift_simplicial_open_closed_in_dimension
-- name    : MindUploadOpen.SimplicialLift.simplicial_open_closed_in_dimension
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:31.095958+00:00
-- url     : https://prove2.me/theorems/474ad03e-9f00-5807-9f86-9fd9ba43f3cf
-- title:
--   Known equivalence of open and closed convex realizations of a simplicial complex
-- statement:
--   A simplicial complex code containing the empty word has, for every fixed natural number d, an open convex realization in dimension d if and only if it has a closed convex realization in dimension d.
-- source:
--   R. Amzi Jeffs, Embedding Dimension Phenomena in Intersection Complete Codes, arXiv:1909.13406v2 (2021-11-16), https://arxiv.org/pdf/1909.13406v2 . Theorem 1.6 and its same-dimension proof, using Theorem 1.8. Ambient space is all of R^d.

import Definitions.hex_bd.hex_83.Def_MOP_SimplicialLift

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift

theorem MindUploadOpen.SimplicialLift.simplicial_open_closed_in_dimension
    (n d : ℕ) (hn : 1 ≤ n) (C : Code n) (hC : ∅ ∈ C)
    (hcomplex : IsSimplicial C) :
    OpenConvexIn n d C ↔ ClosedConvexIn n d C := by sorry
