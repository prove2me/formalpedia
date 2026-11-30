-- Prove2me | Theorems.hex_1f.hex_af.Thm_FoundationsML_MultiClass_multiway_tree_growth_vw_invariant
-- name    : FoundationsML.MultiClass.multiway_tree_growth_vw_invariant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:46:39.959049+00:00
-- url     : https://prove2.me/theorems/1faf9df9-6022-4469-9dc4-9443758213a8
-- title:
--   Multi-way branching: properties of $e(n)=\prod(1-\gamma/i)$, VW-tree visit invariant $I(T)\le e(|T|)$, and $\gamma$-boosting branches (Mansour–McAllester, Lemmas 5.1, 5.3)
-- statement:
--   These are the ingredients of the proof of the main theorem (Theorem 4.1) of Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999): properties of the decay function $e$, Lemma 5.1 on visited-weighted trees, and the reduction step of Lemma 5.3.
--
--   Let $0<\gamma<1$ and put
--   $$
--   e(n)=\prod_{i=1}^{n-1}\Bigl(1-\frac\gamma i\Bigr),\qquad g(k)=\frac{1-e(k)}\gamma .
--   $$
--
--   **1. Properties of $e$ and $g$.** $e(1)=1$; $e(n+1)=(1-\gamma/n)\,e(n)$ for $n\ge1$; $e(n)>0$; $e(k)/k<e(k-1)/(k-1)$ for $k\ge2$; and $g(2)=1$. The quantity $g(k)$, roughly $\ln k$, is the return a $k$-way branch must achieve in the multi-branch procedure.
--
--   **2. Lemma 5.1 (visit step).** A *VW-tree* assigns each leaf $\ell$ a weight $w_\ell\ge0$ and a visitation count $v_\ell\ge1$. Its size is $|T|=\sum_\ell v_\ell$ and its index is
--   $$
--   I(T)=\sum_\ell e(v_\ell)\,w_\ell .
--   $$
--   The VW growth procedure visits a leaf $\hat\ell$ maximizing the subleaf weight $e(v_\ell)w_\ell/v_\ell$ and increments $v_{\hat\ell}$. If $I(T)\le e(|T|)$ before the visit, then $I(T')\le e(|T'|)$ after it. (The optional growth step, which replaces a leaf by $v_\ell$ new leaves of total weight at most $e(v_\ell)w_\ell$, keeps $|T|$ and does not increase $I$. Hence the invariant $I(T)\le e(|T|)$ holds throughout the procedure.)
--
--   **3. Lemma 5.3 (local well-formedness).** If a $k$-way branch at a node of index mass $I_0$, producing children of total index mass $I_1$, is $\gamma$-boosting in the sense $I_0-I_1\ge\gamma\,g(k)\,I_0$, then $I_1\le e(k)\,I_0$. This says that the children's weights obey the growth rule of the VW procedure.
--
--   Together with the global-safety argument (Lemmas 5.2 and 5.4), these give $I(T)\le e(|T|)\le|T|^{-\gamma}$ for every $\gamma$-boosting run of the multi-branch procedure.
--
--   **Formalization Note** The leaves of a VW-tree form an arbitrary finite type, and the visit step is `Function.update v ℓ (v ℓ + 1)`. The condition $\gamma<1$ makes all factors of $e$ positive, which the strict monotonicity of $e(k)/k$ requires.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 4 (definition of g, acceptability) and Section 5, Lemma 5.1, Lemma 5.3 and the inequality e(k)/k < e(k-1)/(k-1) in the proof of Lemma 5.4, pp. 304-306

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem multiway_tree_growth_vw_invariant (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    let g : ℕ → ℝ := fun k => (1 - e k) / γ
    -- basic facts about e and g
    (e 1 = 1 ∧ (∀ n, 1 ≤ n → e (n + 1) = (1 - γ / n) * e n) ∧ (∀ n, 0 < e n) ∧
      (∀ k, 2 ≤ k → e k / k < e (k - 1) / (k - 1)) ∧ g 2 = 1) ∧
    -- Lemma 5.1, visit step: the invariant I(T) ≤ e(|T|) survives a visit of a leaf of
    -- maximal subleaf weight e(v)w/v
    (∀ {L : Type} [Fintype L] [DecidableEq L] (w : L → ℝ) (v : L → ℕ) (ℓ : L),
      (∀ l, 0 ≤ w l) → (∀ l, 1 ≤ v l) →
      (∀ l, e (v l) * w l / v l ≤ e (v ℓ) * w ℓ / v ℓ) →
      ∑ l, e (v l) * w l ≤ e (∑ l, v l) →
      ∑ l, e (Function.update v ℓ (v ℓ + 1) l) * w l ≤ e (∑ l, Function.update v ℓ (v ℓ + 1) l)) ∧
    -- Lemma 5.3: a γ-boosting branch with k children shrinks the index mass by the factor e(k)
    (∀ (k : ℕ) (I₀ I₁ : ℝ), 0 ≤ I₀ → γ * g k * I₀ ≤ I₀ - I₁ → I₁ ≤ e k * I₀) := by sorry

end FoundationsML.MultiClass
