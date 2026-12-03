-- Prove2me | Theorems.hex_33.hex_7a.Thm_ImprovedSteinerForest_Main_large_block_coefficients_nonneg
-- name    : ImprovedSteinerForest.Main.large_block_coefficients_nonneg
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:31:04.176999+00:00
-- url     : https://prove2.me/theorems/337ac211-907e-52b3-94a9-296985f66d61
-- title:
--   Lemma 8.1, large-size part: good coefficients for n ≥ 82 and bad coefficients for n ≥ 162
-- statement:
--   Use the fixed rational weights, parameters and coefficient definitions of Lemma 8.1 and Appendix F.1-F.2 of *Improved Steiner Forest Approximation via Cut Spaces*. Write $c^G_{n,j}$ for the coefficient of the good-block count with state $(n,j)$, and $c^B_n$ for the coefficient of the bad-block count with size $n$. The coefficients use the rational bounds of Section 8.1, the 67 menu rows and the five distinguished rows, with every tabulated weight numerator divided by $10^{14}$.
--
--   For all natural-number block states in the indicated ranges,
--   $$
--   c^G_{n,j}\ge0\quad(n\ge82,\ 1\le j,\ 2j\le n),
--   \qquad
--   c^B_n\ge0\quad(n\ge162).
--   $$
--
--   This is the large-size portion of the exact coefficient certificate, corresponding to the thresholds used in the proof of Lemma 8.1. Combined with the finite checks for $2\le n\le82$ in the good-block case and $2\le n\le162$ in the bad-block case, it gives nonnegativity for every admissible block state.
--
--   **Formalization Note.** The statement uses the existing functions cG and cB in ImprovedSteinerForest.Main.Certificate, with no changes to their definitions.
-- source:
--   Cheshm Jahan, Keshavarz Hedayati, Safari, Shahrezaei, Improved Steiner Forest Approximation via Cut Spaces, Lemma 8.1 (statement p. 40, proof p. 41); Section 7.2, equations (7.1)-(7.2) (p. 37); Appendix F.1-F.2 (pp. 65-67). https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1682.pdf

import Definitions.hex_79.hex_bf.Def_ImprovedSteinerForest_Main_Certificate
open ImprovedSteinerForest.Main.Certificate

theorem ImprovedSteinerForest.Main.large_block_coefficients_nonneg :
    (∀ n j : ℕ, 82 ≤ n → 1 ≤ j → 2 * j ≤ n → 0 ≤ cG n j) ∧
    (∀ n : ℕ, 162 ≤ n → 0 ≤ cB n) := by sorry
