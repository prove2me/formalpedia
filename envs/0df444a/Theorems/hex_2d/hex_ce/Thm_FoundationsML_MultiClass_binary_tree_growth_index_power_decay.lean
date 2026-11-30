-- Prove2me | Theorems.hex_2d.hex_ce.Thm_FoundationsML_MultiClass_binary_tree_growth_index_power_decay
-- name    : FoundationsML.MultiClass.binary_tree_growth_index_power_decay
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:44:37.423605+00:00
-- url     : https://prove2.me/theorems/2dce3ac0-9194-59bd-a732-131dbefc24c6
-- title:
--   Greedy binary tree growth under $\gamma$-weak tree growth: $I(T)\le e(|T|)\le|T|^{-\gamma}$ (Mansour–McAllester, Thm. 3.2)
-- statement:
--   This is Theorem 3.2 of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999), a theorem they attribute to Kearns and Mansour. Under the $\gamma$-weak tree-growth hypothesis, the binary top-down tree-growth procedure produces trees whose index, and hence training error, decays polynomially in the tree size.
--
--   Let $I$ be an index function. For a tree $T$ with leaves $\ell$, write $x_\ell=p_\ell I(q_\ell)$ for the index mass of leaf $\ell$, so that $I(T)=\sum_\ell x_\ell$. The **$\gamma$-weak tree-growth hypothesis** says that every leaf has a binary split reducing its index mass by at least $\gamma x_\ell$. The procedure starts from the one-leaf tree, where $I\le1$, and repeatedly splits a leaf of maximal mass. After $t$ steps the tree has $t+1$ leaves. Define
--   $$
--   e(n)=\prod_{i=1}^{n-1}\Bigl(1-\frac\gamma i\Bigr).
--   $$
--
--   **Theorem.** Let $0\le\gamma\le1$. Let $x^{(t)}$ be nonnegative leaf masses on $t+1$ leaves with $\sum_\ell x^{(0)}_\ell\le1$. Suppose that at each step a leaf $\ell_t$ of maximal mass is split, and that
--   $$
--   \sum_\ell x^{(t+1)}_\ell\le\sum_\ell x^{(t)}_\ell-\gamma\,x^{(t)}_{\ell_t}.
--   $$
--   Then for every $t$
--   $$
--   I(T_t)=\sum_\ell x^{(t)}_\ell\ \le\ e(t+1)\ \le\ (t+1)^{-\gamma}.
--   $$
--   Since the training error satisfies $\hat\epsilon(T)\le I(T)$, it is at most $|T|^{-\gamma}$.
--
--   This is the baseline that the multi-way branching procedure of the source matches: a branch with $k$ children is accepted when its index reduction, scaled by $g(k)=(1-e(k))/\gamma$, still meets the same $\gamma$ threshold.
--
--   **Formalization Note** The tree after $t$ steps is represented only by its vector of leaf masses `x t : Fin (t+1) → ℝ`. The weak tree-growth hypothesis at the chosen leaf is the reduction hypothesis `hstep`. $e(n)$ is a product over `range (n-1)` with $i+1$ in place of $i$.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 3, Definition 1, the definition of e(n) and Theorem 3.2 (attributed to Kearns-Mansour), pp. 302-303

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem binary_tree_growth_index_power_decay (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (x : (t : ℕ) → Fin (t + 1) → ℝ)
    (hx0 : ∀ t l, 0 ≤ x t l) (hI0 : ∑ l, x 0 l ≤ 1) (ℓ : (t : ℕ) → Fin (t + 1))
    (hmax : ∀ t l, x t l ≤ x t (ℓ t))
    (hstep : ∀ t, ∑ l, x (t + 1) l ≤ ∑ l, x t l - γ * x t (ℓ t)) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    ∀ t : ℕ, ∑ l, x t l ≤ e (t + 1) ∧ e (t + 1) ≤ ((t : ℝ) + 1) ^ (-γ) := by sorry

end FoundationsML.MultiClass
