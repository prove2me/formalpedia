-- Prove2me | solution 1 for QuditBH.sumDiffSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:03:02.992637+00:00
-- url     : https://prove2.me/submissions/8e4ffff8-3a1c-4b93-94fe-46502bd4b5b9

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_33.hex_34.Thm_QuditBH_int_sq_nonneg

open QuditBH

theorem solution (x : Int) : ∀ (xs : List Int), 0 <= sumDiffSq x xs
  | [] => by simp [sumDiffSq]
  | y :: ys => by
    simp only [sumDiffSq]
    have h1 : 0 <= (x - y) * (x - y) := int_sq_nonneg (x - y)
    have h2 : 0 <= sumDiffSq x ys := solution x ys
    omega
