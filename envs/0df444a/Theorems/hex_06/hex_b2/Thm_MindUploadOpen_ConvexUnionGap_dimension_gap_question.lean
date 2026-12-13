-- Prove2me | Theorems.hex_06.hex_b2.Thm_MindUploadOpen_ConvexUnionGap_dimension_gap_question
-- name    : MindUploadOpen.ConvexUnionGap.dimension_gap_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:50:54.156215+00:00
-- url     : https://prove2.me/theorems/06b2d2ee-fe9b-5194-ad9d-992967af2b6c
-- title:
--   Is there a one-step dimension gap between convex realization and convex-union realization?
-- statement:
--   This is the affirmative proposition asking whether there exist natural numbers n, d and a simplicial complex K on n labels such that K is realizable as the nerve of arbitrary convex sets in dimension d, realizable in dimension d+1 by open convex sets with convex union, but has no such convex-union realization in dimension d.
-- source:
--   R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 ; International Mathematics Research Notices 2021(9), 7132-7158, doi:10.1093/imrn/rnz055. Formalization follows arXiv v2. Question 10.7, positive formulation of an open existence question. Neither a positive conjecture attributed to the authors nor a family of separate fixed-d problems. Each representability condition quantifies its own family.

import Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap

theorem MindUploadOpen.ConvexUnionGap.dimension_gap_question :
    ∃ (n d : ℕ) (K : Code n), IsSimplicial K ∧
      Representable n d K ∧ UnionRepresentable n (d + 1) K ∧
      ¬ UnionRepresentable n d K := by
  sorry
