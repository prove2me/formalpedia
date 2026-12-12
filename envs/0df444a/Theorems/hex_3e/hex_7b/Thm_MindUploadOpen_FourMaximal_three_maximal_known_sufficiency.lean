-- Prove2me | Theorems.hex_3e.hex_7b.Thm_MindUploadOpen_FourMaximal_three_maximal_known_sufficiency
-- name    : MindUploadOpen.FourMaximal.three_maximal_known_sufficiency
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T19:52:29.966777+00:00
-- url     : https://prove2.me/theorems/3e7b04f1-8734-5064-9735-42ec03c1409e
-- title:
--   Known sufficiency for at most three maximal codewords
-- statement:
--   A neural code containing the empty codeword, with at most three maximal codewords and no local obstructions, has an open convex realization.
-- source:
--   Ahmed, Crepeau, Flores, Isekenegbe, Perez, Shiu, Convexity of Neural Codes with Four Maximal Codewords, arXiv:2510.20323v1 (23 October 2025), https://arxiv.org/html/2510.20323v1 . Proposition 2.31 (Johnston–Shiu–Spinner theorem). Known result for at most three maximal codewords.

import Definitions.hex_5e.hex_df.Def_MOP_FourMaximal

theorem MindUploadOpen.FourMaximal.three_maximal_known_sufficiency
    (n : ℕ) (C : MindUploadOpen.ConvexCodes.Code n)
    (hempty : (∅ : Finset (Fin n)) ∈ C)
    (hmax : MindUploadOpen.FourMaximal.MaximalCountAtMost C 3)
    (hlocal : MindUploadOpen.FourMaximal.NoLocalObstructions C) :
    MindUploadOpen.ConvexCodes.OpenConvex n C := by
  sorry
