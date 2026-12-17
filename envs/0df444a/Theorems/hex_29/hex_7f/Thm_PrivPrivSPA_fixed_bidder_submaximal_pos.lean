-- Prove2me | Theorems.hex_29.hex_7f.Thm_PrivPrivSPA_fixed_bidder_submaximal_pos
-- name    : PrivPrivSPA.fixed_bidder_submaximal_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:10:46.694791+00:00
-- url     : https://prove2.me/theorems/297f1dc4-5cc2-5587-a02f-ea7e0e119b52
-- title:
--   Each bidder is sometimes below the highest value
-- statement:
--   Let $\lambda$ be an exchangeable prior giving positive probability to a profile with two distinct values. Then for each bidder $i$, $$\Pr_\lambda[v_i<\max_j v_j]>0.$$ This is the prior-side obstruction to assigning the good efficiently to a fixed bidder.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, Appendix B, proof of Theorem 4.1, Cases 2 and 3, p. 31.

import Definitions.hex_33.hex_12.Def_PrivPrivSPA_Prior
open PrivPrivSPA MeasureTheory

theorem PrivPrivSPA.fixed_bidder_submaximal_pos {N : ℕ} (P : SymPrior N)
    (hP : ∃ v ∈ P.pmf.support, ∃ i j, v i ≠ v j) (i : Fin N) :
    P.law {v | v i < maxv v} ≠ 0 := by sorry
