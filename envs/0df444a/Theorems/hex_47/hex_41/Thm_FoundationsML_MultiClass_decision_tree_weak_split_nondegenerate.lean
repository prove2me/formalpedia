-- Prove2me | Theorems.hex_47.hex_41.Thm_FoundationsML_MultiClass_decision_tree_weak_split_nondegenerate
-- name    : FoundationsML.MultiClass.decision_tree_weak_split_nondegenerate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:40.428069+00:00
-- url     : https://prove2.me/theorems/4741d35f-0fa8-56ee-bd8c-05445fbbccc0
-- title:
--   Kearns–Mansour Lemma 2: a weak-hypothesis split is non-degenerate
-- statement:
--   This is Lemma 2 of Kearns and Mansour, *On the boosting ability of top-down decision tree learning algorithms* (STOC 1996; JCSS 1999). The chapter notes of Chapter 9 of Mohri, Rostamizadeh and Talwalkar cite it for the boosting property of greedy decision-tree learning. It shows that a split by a weak hypothesis cannot be degenerate.
--
--   **Setting.** Let $P$ be a probability distribution on a finite set $\Omega$, representing the inputs reaching a leaf $\ell$ of a decision tree. Let $f:\Omega\to\{0,1\}$ be the target and $h:\Omega\to\{0,1\}$ the function placed at $\ell$. Set
--   $$q=\Pr_P[f=1],\qquad\tau=\Pr_P[h=1],\qquad r=\Pr_P[f=1\mid h=1],\qquad p=\Pr_P[f=1\mid h=0],$$
--   so that $q=(1-\tau)p+\tau r$, and let $\delta=r-p$. The balanced distribution $P'$ gives equal total weight to positive and negative examples:
--   $$P'(x)=\frac{P(x)}{2q}\ \text{ if }f(x)=1,\qquad P'(x)=\frac{P(x)}{2(1-q)}\ \text{ if }f(x)=0.$$
--
--   **Statement.** Let $\gamma>0$. If $h$ witnesses the Weak Hypothesis Assumption for the balanced distribution, that is,
--   $$\Pr_{P'}[h(x)\ne f(x)]\le\tfrac12-\gamma,$$
--   then
--   $$\tau(1-\tau)\,\delta\;\ge\;\gamma\,q(1-q).$$
--
--   So the split is not degenerate: $\tau$ is bounded away from $0$ and $1$, and the conditional label probabilities $p$ and $r$ of the two children are separated. This is the only place where the Weak Hypothesis Assumption enters the Kearns–Mansour analysis of top-down tree learning.
--
--   **Formalization Note.** The distribution is a nonnegative weight function summing to $1$, and the Booleans $f,h$ are read as $\{0,1\}$. The conditional probabilities are quotients; when $\tau\in\{0,1\}$ or $q\in\{0,1\}$ these are Lean's junk values, and the statement still holds, since the hypothesis is then unsatisfiable or both sides vanish.
-- source:
--   Kearns, Mansour, On the boosting ability of top-down decision tree learning algorithms, STOC 1996 / JCSS 58 (1999); draft https://www.cis.upenn.edu/~mkearns/papers/topdown.pdf, p. 7, Section 5.1, Lemma 2 with Eqs. (8)-(10). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (Chapter notes), p. 236

import Mathlib

namespace FoundationsML.MultiClass

theorem decision_tree_weak_split_nondegenerate {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (f h : Ω → Bool) (γ : ℝ) (hγ : 0 < γ) :
    let q : ℝ := ∑ x, if f x then P x else 0
    let τ : ℝ := ∑ x, if h x then P x else 0
    let r : ℝ := (∑ x, if f x ∧ h x then P x else 0) / τ
    let p : ℝ := (∑ x, if f x ∧ ¬ h x then P x else 0) / (1 - τ)
    let P' : Ω → ℝ := fun x => if f x then P x / (2 * q) else P x / (2 * (1 - q))
    (∑ x, if h x ≠ f x then P' x else 0) ≤ 1 / 2 - γ →
      γ * (q * (1 - q)) ≤ τ * (1 - τ) * (r - p) := by sorry

end FoundationsML.MultiClass
