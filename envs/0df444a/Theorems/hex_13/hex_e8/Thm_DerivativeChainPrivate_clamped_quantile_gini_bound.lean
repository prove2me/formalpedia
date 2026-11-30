-- Prove2me | Theorems.hex_13.hex_e8.Thm_DerivativeChainPrivate_clamped_quantile_gini_bound
-- name    : DerivativeChainPrivate.clamped_quantile_gini_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-28T17:10:50.231426+00:00
-- url     : https://prove2.me/theorems/13e8ee92-2931-537a-87e5-e03b2c01a3e2
-- title:
--   Sharp Clamped-Quantile Gini Inequality on $[-R, R]$
-- statement:
--   Let $n \ge 1$, $R > 0$, and $r_0, \dots, r_{n-1} \in [-R, R]$ with empirical mean zero ($\sum_{i=0}^{n-1} r_i = 0$). Set the empirical variance $V := \frac{1}{n}\sum_{i=0}^{n-1} r_i^2$, normalized variance $v := V/R^2 \in [0, 1]$, and ordered Gini functional
--
--   $$
--   G(r) := \frac{1}{n}\sum_{i=0}^{n-1} \frac{2i + 1 - n}{n}\, r_i.
--   $$
--
--   Then
--
--   $$
--   G(r) \;\le\; R\,\psi_{\mathrm{Gini}}(v), \qquad \psi_{\mathrm{Gini}}(v) := \begin{cases} \sqrt{\dfrac{v}{3}}, & v \le \dfrac{1}{3}, \\[8pt] \dfrac{1}{2} - \dfrac{3}{8}(1 - v)^2, & v > \dfrac{1}{3}. \end{cases}
--   $$
--
--   This sharp variance-constrained Gini inequality (attained in the continuum limit by symmetrically clamped uniform quantiles) strengthens the classical $\sqrt{V/3}$ bound on the entire range $v \in (\frac{1}{3}, 1]$ and yields the real-root global Wasserstein-1 tower bound $< (\frac{5}{2} + \frac{1}{4}\ln 3)R$.
-- source:
--   Derivative-Chain Research Delivery (2026-11-20), direct_q1_q2_synthesis_and_new_theorems.md, Section 3, Lemma 2.1.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

theorem DerivativeChainPrivate.clamped_quantile_gini_bound {n : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (R : ℝ) (hR : 0 < R)
    (hmean : ∑ i : Fin n, r i = 0)
    (hr : ∀ i, |r i| ≤ R) :
    let V : ℝ := (∑ i : Fin n, (r i) ^ 2) / (n : ℝ)
    let v : ℝ := V / R ^ 2
    let G : ℝ := (∑ i : Fin n, ((2 * (i.val : ℝ) + 1 - (n : ℝ)) / (n : ℝ)) * r i) / (n : ℝ)
    G ≤ R * (if v ≤ (1 : ℝ) / 3 then Real.sqrt (v / 3) else (1 : ℝ) / 2 - (3 : ℝ) / 8 * (1 - v) ^ 2) := by sorry
