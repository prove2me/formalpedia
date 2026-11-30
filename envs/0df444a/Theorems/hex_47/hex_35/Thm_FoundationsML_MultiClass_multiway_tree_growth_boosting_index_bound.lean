-- Prove2me | Theorems.hex_47.hex_35.Thm_FoundationsML_MultiClass_multiway_tree_growth_boosting_index_bound
-- name    : FoundationsML.MultiClass.multiway_tree_growth_boosting_index_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:15:30.837359+00:00
-- url     : https://prove2.me/theorems/47356095-7659-5815-89aa-fe25739e2278
-- title:
--   $\gamma$-boosting runs of the multi-branch tree-growth procedure achieve $I(T)\le e(|T|)\le|T|^{-\gamma}$ (Mansour–McAllester, Theorem 4.1)
-- statement:
--   This is the main theorem (Theorem 4.1) of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999).
--
--   Fix $\gamma\in(0,1)$ and a target size $s>0$, and let
--   $$
--   e(n)=\prod_{i=1}^{n-1}\Bigl(1-\frac{\gamma}{i}\Bigr),\qquad g(k)=\frac{1-e(k)}{\gamma}.
--   $$
--   The multi-branch tree-growth procedure grows a decision tree $T$ one expansion at a time. The **weight** of a node $m$ is $w_m=p_mI(q_m)$, its reach probability times the index of its label distribution. The index of a tree is $I(T)=\sum_{\ell\ \text{leaf}}w_\ell$, and $|T|$ is its number of leaves. While $|T|<s$, the procedure:
--
--   1. selects a leaf $\ell$ of maximal weight among the current leaves;
--   2. replaces it by a branching $h$ with $|R_h|\ge2$ children that is **acceptable**, meaning $|R_h|=2$ or $|T|<e(|R_h|)\,s\,\gamma/(2|R_h|)$.
--
--   The run is **$\gamma$-boosting** if every chosen branching satisfies $p_\ell\,\Delta(S_\ell,h)\ge\gamma\,g(|R_h|)\,p_\ell I(q_\ell)$, i.e.
--   $$
--   w_\ell-\sum_{c\in C(\ell)}w_c\ \ge\ \gamma\,g(|R_h|)\,w_\ell .
--   $$
--
--   **Theorem.** If $T$ is produced by a $\gamma$-boosting run of the multi-branch tree-growth procedure, starting from a root of weight at most $1$, then
--   $$
--   I(T)\le e(|T|)\le|T|^{-\gamma}.
--   $$
--
--   Since the training error is at most the index for the indices considered, the procedure keeps the guarantee of the binary Kearns–Mansour analysis. It can also exploit multi-way branches that make faster progress, even when the weak tree-growth hypothesis fails.
--
--   **Formalization Note** The final tree has nodes `Fin n` with root `0` and a parent map with `parent c < c`. Step $\tau(m)$ expands internal node $m$; $\tau$ is a bijection from internal nodes onto $\{0,\dots,J-1\}$ with parents expanded before children. The leaves before step $t$ are the nodes whose parent was expanded before $t$ (or the root) and which are themselves not expanded before $t$. Weights are abstract nonnegative reals, and $|T|\ge s$ at the end. The proof assembles Lemma 5.2 (`multiway_tree_growth_safe_vw_tree_index_bound`), the Lemma 5.4 bound (`multiway_tree_growth_global_safety_bound`), and $e(n)\le n^{-\gamma}$ from Theorem 3.2 (`binary_tree_growth_index_power_decay`).
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 4, multi-branch tree growth procedure, acceptability, gamma-boosting runs and Theorem 4.1, p. 304; proof in Section 5 (Lemmas 5.1-5.4), pp. 304-306

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiway_tree_growth_boosting_index_bound (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (n : ℕ) (hn : 0 < n)
    (parent : Fin n → Fin n) (hpar : ∀ c : Fin n, c ≠ ⟨0, hn⟩ → parent c < c)
    (w : Fin n → ℝ) (hw0 : ∀ x, 0 ≤ w x) (hw1 : w ⟨0, hn⟩ ≤ 1)
    (τ : Fin n → ℕ) (J : ℕ) (s : ℝ) (hs : 0 < s) :
    let e : ℕ → ℝ := fun j => ∏ i ∈ range (j - 1), (1 - γ / (i + 1))
    let g : ℕ → ℝ := fun k => (1 - e k) / γ
    -- the final tree: node `⟨0, hn⟩` is the root, `kids m` the children of `m`, weights `w = p I(q)`
    let kids : Fin n → Finset (Fin n) := fun m => univ.filter fun c => c ≠ ⟨0, hn⟩ ∧ parent c = m
    -- the leaves of the tree grown before step `t`; step `τ m` expands the internal node `m`
    let leaves : ℕ → Finset (Fin n) := fun t =>
      univ.filter fun x => (x = ⟨0, hn⟩ ∨ τ (parent x) < t) ∧ (kids x = ∅ ∨ t ≤ τ x)
    (∀ a b, (kids a).Nonempty → (kids b).Nonempty → τ a = τ b → a = b) →
    (∀ a, (kids a).Nonempty → τ a < J) →
    (∀ t < J, ∃ a, (kids a).Nonempty ∧ τ a = t) →
    (∀ c, (kids c).Nonempty → c ≠ ⟨0, hn⟩ → τ (parent c) < τ c) →
    -- the expanded leaf maximizes the weight `p_l I(q_l)` among the current leaves
    (∀ m, (kids m).Nonempty → ∀ x ∈ leaves (τ m), w x ≤ w m) →
    -- `γ`-boosting: the chosen branch (with `|R_h| ≥ 2`) satisfies `p_l Δ(S_l, h) ≥ γ g(|R_h|) p_l I(q_l)`
    (∀ m, (kids m).Nonempty → 2 ≤ (kids m).card ∧
      γ * g (kids m).card * w m ≤ w m - ∑ c ∈ kids m, w c) →
    -- acceptability for target size `s`
    (∀ m, (kids m).Nonempty → (kids m).card = 2 ∨
      ((leaves (τ m)).card : ℝ) < e (kids m).card * s * γ / (2 * (kids m).card)) →
    -- the loop has stopped: `|T| ≥ s`
    s ≤ ((leaves J).card : ℝ) →
    -- `I(T) ≤ e(|T|) ≤ |T|^{-γ}`
    ∑ l ∈ univ.filter (fun l => kids l = ∅), w l ≤ e (univ.filter fun l => kids l = ∅).card ∧
      e (univ.filter fun l => kids l = ∅).card ≤
        ((univ.filter fun l => kids l = ∅).card : ℝ) ^ (-γ) := by sorry

end FoundationsML.MultiClass
