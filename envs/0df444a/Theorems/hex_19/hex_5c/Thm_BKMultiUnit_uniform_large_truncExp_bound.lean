-- Prove2me | Theorems.hex_19.hex_5c.Thm_BKMultiUnit_uniform_large_truncExp_bound
-- name    : BKMultiUnit.uniform_large_truncExp_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:35:08.196803+00:00
-- url     : https://prove2.me/theorems/195cd5e2-7256-5dfd-8a04-0bd6b3242679
-- title:
--   A uniform balanced-market revenue bound for at least 100 buyers
-- statement:
--   Let $n\ge100$ and $t_n=\lceil(e^{1/e}-1)n+1.05\log n\rceil$. Throughout the truncated exponential family $1\le r\le e$,
--   $$
--   \mathrm{RevVCG}_{n:n+t_n}(F_{(0,r)})\ge n.
--   $$
--   This is the normalized upper-bound estimate in Theorem 3.2. It includes the entire interval of endpoints in a single statement.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Theorem 3.2, p. 13, and the normalized revenue criterion in its proof, Appendix E.1, pp. 46–47. The cutoff 100 is used in the present moment estimate.

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_ef.hex_77.Def_BKMultiUnit_tn
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp

open MeasureTheory
open scoped ENNReal

theorem BKMultiUnit.uniform_large_truncExp_bound (n : ℕ) (hn : 100 ≤ n) (r : ℝ) (hr : r ∈ Set.Icc (1:ℝ) (Real.exp 1)) :
    (n:ℝ≥0∞) ≤ revVCG n (n+tn n) (truncExp r) := by sorry
