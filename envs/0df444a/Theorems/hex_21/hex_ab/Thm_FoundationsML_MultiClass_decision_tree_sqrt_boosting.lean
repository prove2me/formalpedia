-- Prove2me | Theorems.hex_21.hex_ab.Thm_FoundationsML_MultiClass_decision_tree_sqrt_boosting
-- name    : FoundationsML.MultiClass.decision_tree_sqrt_boosting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:43.823386+00:00
-- url     : https://prove2.me/theorems/21abb20d-0162-4e6b-be53-f2991b59638f
-- title:
--   Boosting with $G(q)=2\sqrt{q(1-q)}$: $(1/\epsilon)^{4/\gamma^2}$ splits suffice (Kearns–Mansour Theorem 10)
-- statement:
--   This is Theorem 10 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999), p. 12, for the criterion $G(q)=2\sqrt{q(1-q)}$, assembled at the level of leaves. The exponent is the improved $4/\gamma^2$ (the source states $32/\gamma^2$); see `decision_tree_sqrt_criterion_recurrence`. The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite this paper.
--
--   **Setting.** The tree $T_t$ has $n_t\le t$ leaves $\ell$, with weights $w_t(\ell)\ge0$ summing to $1$ and positive fractions $q_t(\ell)\in[0,1]$. The potential and the training error are
--   $$G_t=\sum_\ell w_t(\ell)\,2\sqrt{q_t(\ell)(1-q_t(\ell))},\qquad \epsilon_t=\sum_\ell w_t(\ell)\min\{q_t(\ell),1-q_t(\ell)\}.$$
--   By Lemma 7 of the source (Eq. (28)), splitting any leaf $\ell$ with the witness of the Weak Hypothesis Assumption (advantage $\gamma\in(0,1]$) decreases the potential by at least $w_t(\ell)$ times
--   $$\frac{\gamma^2(1-2q)^2\sqrt{q(1-q)}}{2}+2\gamma^2\big(q(1-q)\big)^{3/2},\qquad q=q_t(\ell).$$
--   Since the algorithm performs the best split, this lower bound holds for every leaf $\ell$.
--
--   **Statement.** For every $\epsilon\in(0,1]$ and every $t\ge1$ with
--   $$t\ge\Big(\frac1\epsilon\Big)^{4/\gamma^2},$$
--   we have $\epsilon_t\le G_t\le\epsilon$.
--
--   Thus, with the criterion $2\sqrt{q(1-q)}$, a number of splits polynomial in $1/\epsilon$ suffices. This contrasts with the quasi-polynomial bound for the entropy (Theorem 9) and the exponential bound for the Gini index (Theorem 8).
--
--   **Formalization Note.** The leaves at time $t$ are indexed by `Fin (n t)`. The per-leaf drop of Lemma 7 is taken as a hypothesis, as in the source's proof.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 12, Theorem 10 and its proof, Eqs. (45)-(47), using Lemma 7 Eq. (28). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_sqrt_boosting (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (n : ℕ → ℕ) (hn : ∀ t, 1 ≤ t → n t ≤ t)
    (w q : (t : ℕ) → Fin (n t) → ℝ) (hw0 : ∀ t l, 0 ≤ w t l) (hw1 : ∀ t, ∑ l, w t l = 1)
    (hq0 : ∀ t l, 0 ≤ q t l) (hq1 : ∀ t l, q t l ≤ 1)
    (hstep : ∀ t, 1 ≤ t → ∀ l : Fin (n t),
      ∑ l', w (t + 1) l' * (2 * Real.sqrt (q (t + 1) l' * (1 - q (t + 1) l'))) ≤
        ∑ l', w t l' * (2 * Real.sqrt (q t l' * (1 - q t l'))) -
          w t l * (γ ^ 2 * (1 - 2 * q t l) ^ 2 * Real.sqrt (q t l * (1 - q t l)) / 2 +
            2 * γ ^ 2 * Real.sqrt (q t l * (1 - q t l)) ^ 3)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ t : ℕ, 1 ≤ t → (1 / ε) ^ (4 / γ ^ 2) ≤ (t : ℝ) →
      ∑ l, w t l * min (q t l) (1 - q t l) ≤
          ∑ l, w t l * (2 * Real.sqrt (q t l * (1 - q t l))) ∧
        ∑ l, w t l * (2 * Real.sqrt (q t l * (1 - q t l))) ≤ ε := by sorry

end FoundationsML.MultiClass
