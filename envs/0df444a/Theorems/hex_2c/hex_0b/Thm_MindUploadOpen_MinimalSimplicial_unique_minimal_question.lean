-- Prove2me | Theorems.hex_2c.hex_0b.Thm_MindUploadOpen_MinimalSimplicial_unique_minimal_question
-- name    : MindUploadOpen.MinimalSimplicial.unique_minimal_question
-- status  : Disproved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:09:14.233715+00:00
-- url     : https://prove2.me/theorems/2c0b5157-bacb-52db-87fe-f75952ddb794
-- title:
--   Is the minimal simplicial complex representing an intersection-complete neural code unique up to isomorphism?
-- statement:
--   This is the affirmative proposition for the question whether, for every finite intersection-complete code C containing the empty set, there exists a minimal simplicial complex K having C as a minor, and every such minimal simplicial complex is isomorphic to K as a code. Minimality is determined in the minor order over simplicial complexes on arbitrary finite label sets.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 7.2.2, positive formulation. Existence and uniqueness of a minimal isomorphism class, not uniqueness of its labeling or of the isomorphism itself. No embedding dimension or least-element assertion is added.

import Definitions.hex_1c.hex_de.Def_MOP_MinimalSimplicial

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.MinimalSimplicial

theorem MindUploadOpen.MinimalSimplicial.unique_minimal_question
    (n : ℕ) (C : Code n) (hzero : ∅ ∈ C)
    (hcomplete : IntersectionComplete C) :
    ∃ (m : ℕ) (K : Code m),
      IsMinimalSimplicialAbove C K ∧
      ∀ (k : ℕ) (L : Code k),
        IsMinimalSimplicialAbove C L → CodeIsomorphic L K := by
  sorry
