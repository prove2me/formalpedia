-- Prove2me | solution 1 for CutRankHarsanyiExt.interlacing_upper_tail_decomp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:00:13.176623+00:00
-- url     : https://prove2.me/submissions/b9d85e2f-428a-48de-bfb6-0b3b81a83d95

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS
import Theorems.hex_91.hex_26.Thm_CutRankHarsanyiExt_allNonneg_sum_nonneg
import Theorems.hex_a9.hex_e7.Thm_CutRankHarsanyiExt_interlacing_lower_convex_decomp

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution
    (p1 p2 : Int) (pTail q : List Int) (hdom : Dom q pTail) :
    AllNonneg (subList q pTail) ∧
    sumInt (subList q pTail) = sumInt q - sumInt pTail ∧
    sumInt pTail ≤ sumInt q ∧
    p1 + p2 + sumInt pTail = sumInt (p1 :: p2 :: pTail) := by
  have h := interlacing_lower_convex_decomp q pTail hdom
  have hs_nn := allNonneg_sum_nonneg (subList q pTail) h.1
  exact ⟨h.1, h.2, by omega, by simp only [sumInt]; omega⟩
