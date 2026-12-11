-- Prove2me | Theorems.hex_43.hex_e0.Thm_MindUploadOpen_LocalMinor_great_minor_question
-- name    : MindUploadOpen.LocalMinor.great_minor_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:39:57.852164+00:00
-- url     : https://prove2.me/theorems/43e051f8-550f-588a-92bf-84fc9d90dc81
-- title:
--   Does a locally great neural code remain locally great after taking a minor?
-- statement:
--   The affirmative proposition of the question whether, for arbitrary finite neural codes C and D containing the empty set, if there is a surjective morphism from C to D and C is locally great, then D is also locally great.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Question 7.2.5, first question, positive formulation. Minor means a surjective proper-trunk-preserving morphism as in Definitions 3.1.1 and 4.1.1. No convex realization is assumed.

import Definitions.hex_c8.hex_b0.Def_MOP_LocalMinor

noncomputable section
open MindUploadOpen.ConvexCodes MindUploadOpen.SparseDimensions
open MindUploadOpen.SimplicialLift MindUploadOpen.ConvexUnionGap
open MindUploadOpen.AlexanderUnion MindUploadOpen.LocalMinor

theorem MindUploadOpen.LocalMinor.great_minor_question
    (n m : ℕ) (C : Code n) (D : Code m)
    (hCzero : ∅ ∈ C) (hDzero : ∅ ∈ D)
    (hminor : IsMinor D C) (hgreat : LocallyGreat C) :
    LocallyGreat D := by
  sorry
