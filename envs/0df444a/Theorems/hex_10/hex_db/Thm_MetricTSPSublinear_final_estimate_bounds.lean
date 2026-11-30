-- Prove2me | Theorems.hex_10.hex_db.Thm_MetricTSPSublinear_final_estimate_bounds
-- name    : MetricTSPSublinear.final_estimate_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:37:45.99298+00:00
-- url     : https://prove2.me/theorems/10dba31d-c28a-5ec5-9ec2-ee03478cc4b1
-- title:
--   Final estimate $\widehat L$: $0\le\widehat L\le L\le K$ and $\widehat L\ge L-\tau-4\varepsilon\widehat M$
-- statement:
--   The guarantees of the **returned estimate** $\widehat L$ (Algorithm 1, line 7) in the proof of Lemma 9.1 of Azarmehr–Behnezhad (Section 9.3).
--
--   **Setting.**
--
--   1. $\Sigma_K=\sum_{P\text{ regular}}K_P$ is the total of the regular-cell solutions.
--   2. $A=\sum_{P\text{ contracted}}A_P$ and $\tau=\sum_{P\text{ contracted}}\tau_P$.
--   3. $L=\Sigma_K+A-\tau=w(F_{\mathrm{dual}})$ is the weight of the dual solution, with $0\le L\le K$ (dual feasibility, Claim 6.1).
--   4. $\widehat A,\widehat\tau$ are the estimates of Section 9.2, $\widehat M$ is the MST estimate, and $0\le\varepsilon\le1/40$.
--
--   The algorithm returns
--   $$
--   \widehat L=\max\big\{0,\ \Sigma_K+\widehat A-2\widehat\tau-3\varepsilon\widehat M\big\}.
--   $$
--
--   **Claim.** Assume the estimates satisfy (13):
--   $$
--   |\widehat A-A|\le\varepsilon\widehat M,\qquad\frac{\tau}{2}-\varepsilon\widehat M\le\widehat\tau\le\tau.
--   $$
--   Then:
--
--   1. $0\le\widehat L\le L\le K$;
--   2. $\widehat L\ge L-\tau-4\varepsilon\widehat M$, where $L-\tau=\Sigma_K+A-2\tau$;
--   3. if moreover $M\le\widehat M\le(1+\varepsilon/4)M$ for the MST weight $M\ge0$, and $L-\tau\ge3M/4$, then
--   $$
--   \widehat L\ge\frac{1+\varepsilon}{2}\,\widehat M.
--   $$
--
--   These are the two guarantees of Lemma 9.1, obtained deterministically from the success event (13) of the estimators and from the Markov step. The paper writes: "the definition of the returned estimate gives $0\le\widehat L\le L\le K$ and $\widehat L\ge L-\tau-4\varepsilon\widehat M$ … The lower bound on $\widehat L$ therefore gives $\widehat L\ge(1+\varepsilon)\widehat M/2$."
--
--   **Formalization Note** The constant $1/40$ makes "$\varepsilon$ chosen sufficiently small" explicit.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Algorithm 1 line 7 (p.33) and Section 9.3, Proof of Lemma 9.1 (p.42)

import Mathlib

namespace MetricTSPSublinear

theorem final_estimate_bounds (SK A τ Ahat τhat ε Mhat M K : ℝ) (hε : 0 ≤ ε) (hε40 : ε ≤ 1 / 40)
    (hA : |Ahat - A| ≤ ε * Mhat) (hτ1 : τ / 2 - ε * Mhat ≤ τhat) (hτ2 : τhat ≤ τ)
    (hL0 : 0 ≤ SK + A - τ) (hLK : SK + A - τ ≤ K) :
    0 ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ∧
    max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ≤ SK + A - τ ∧
    max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ≤ K ∧
    SK + A - 2 * τ - 4 * ε * Mhat ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat) ∧
    (0 ≤ M → M ≤ Mhat → Mhat ≤ (1 + ε / 4) * M → 3 * M / 4 ≤ SK + A - 2 * τ →
      (1 + ε) / 2 * Mhat ≤ max 0 (SK + Ahat - 2 * τhat - 3 * ε * Mhat)) := by sorry

end MetricTSPSublinear
