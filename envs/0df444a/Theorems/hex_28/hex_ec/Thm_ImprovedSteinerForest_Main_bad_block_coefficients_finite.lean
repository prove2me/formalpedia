-- Prove2me | Theorems.hex_28.hex_ec.Thm_ImprovedSteinerForest_Main_bad_block_coefficients_finite
-- name    : ImprovedSteinerForest.Main.bad_block_coefficients_finite
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:17.072943+00:00
-- url     : https://prove2.me/theorems/28ecc0c3-9b71-5a20-8db0-a5728a8ccae0
-- title:
--   Lemma 8.1, finite bad-block check: nonnegativity for 2 ≤ n ≤ 162
-- statement:
--   Use the fixed rational weights, parameters and coefficient definitions of Lemma 8.1 and Appendix F.1-F.2 of *Improved Steiner Forest Approximation via Cut Spaces*. Write $c^G_{n,j}$ for the coefficient of the good-block count with state $(n,j)$, and $c^B_n$ for the coefficient of the bad-block count with size $n$. The coefficients use the rational bounds of Section 8.1, the 67 menu rows and the five distinguished rows, with every tabulated weight numerator divided by $10^{14}$.
--
--   For every integer satisfying $2\le n\le162$,
--   $$c^B_n\ge0.$$
--
--   These are the 161 bad-block sizes in the finite calculation specified by the proof of Lemma 8.1. Together with the large-size nonnegativity statement for $n\ge162$, this component yields the bad-block part of the complete certificate.
--
--   **Formalization Note.** The coefficient is the existing function cB in ImprovedSteinerForest.Main.Certificate. In particular, its small-size remainder includes the supremum over real $s\ge2$ from equation (7.1); no restriction to integer $s$ or numerical sampling is imposed.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (statement p. 40, proof p. 41); Section 7.2, equations (7.1)-(7.2) (p. 37); Appendix F.1-F.2 (pp. 65-67). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.bad_block_coefficients_finite (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 162) : 0 ≤ cB n := by sorry
