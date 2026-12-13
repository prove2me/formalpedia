-- Prove2me | Theorems.hex_1a.hex_6b.Thm_MindUploadOpen_MinimalSimplicial_intersection_complete_iff_simplicial_minor
-- name    : MindUploadOpen.MinimalSimplicial.intersection_complete_iff_simplicial_minor
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:09:00.532234+00:00
-- url     : https://prove2.me/theorems/1a6bd2a9-f3c0-5977-9e4b-60364e035d3f
-- title:
--   Corollary 3.4.3 — Representing an intersection-complete code by a simplicial complex
-- statement:
--   A finite neural code C containing the empty set is intersection-complete if and only if there is a surjective morphism from some finite simplicial complex K containing the empty set onto C.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Corollary 3.4.3. The image formulation is expressed by existence of a surjective morphism. The ground set of the simplicial complex can differ from that of C.

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

theorem MindUploadOpen.MinimalSimplicial.intersection_complete_iff_simplicial_minor
    (n : ℕ) (C : Code n) (hzero : ∅ ∈ C) :
    IntersectionComplete C ↔
      ∃ (m : ℕ) (K : Code m),
        ∅ ∈ K ∧ IsSimplicial K ∧ IsMinor C K := by
  sorry
