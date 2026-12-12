-- Prove2me | Theorems.hex_2c.hex_f2.Thm_RandAKR_lemma_13
-- name    : RandAKR.lemma_13
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:23:48.025684+00:00
-- url     : https://prove2.me/theorems/2cf27686-2dc6-5836-87b7-a4b68e09544c
-- title:
--   Lemma 13 — rectangular covers with fewer than $a$ rows and $b$ columns
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   A *symmetric restriction* leaves free the cells of a rectangle $A\times B$, fixes all other cells, and is invariant under every permutation of the free rows $A$ and of the free columns $B$. It is *linear* if $|A|\ge\alpha p$ and $|B|\ge\alpha q$ for a fixed $\alpha>0$.
--
--   Fix $\alpha>0$. There is $\delta>0$ such that, whenever $T\le\delta\,p\sqrt q$, every nonconstant symmetric restriction with $|A|\ge\alpha p$ free rows and $|B|\ge\alpha q$ free columns has the following properties on each sign.
--
--   1. The sign accepts the union of fewer than $a$ full rows and fewer than $b$ full columns of the free rectangle: there are $A_0\subseteq A$ and $B_0\subseteq B$ with
--   $$|A_0|<a,\qquad |B_0|<b,\qquad (A_0\times B)\cup(A\times B_0)\ \text{accepted}.$$
--   2. No accepted graph has both at least $a$ isolated free rows and at least $b$ isolated free columns.
--
--   This is the bipartite counterpart of Lemmas 7 and 8.
--
--   **Formalization Note** The paper's hypothesis $T=o(p\sqrt q)$ becomes $T\le\delta\,p\sqrt q$, with $\delta$ depending only on the fixed constants. No separate size threshold is needed: the column bound $T\ge(q+1)/6$ together with $T\le\delta p\sqrt q$ already forces $p$ and $q$ to be large when $\delta$ is small. As in the paper, this is a step of a proof by contradiction: Theorem 2 implies that for small $\delta$ no such $g$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 9, Lemma 13, with the conventions of Section 6 (p. 8)

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem lemma_13 (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      ∀ (ρ : Restriction (Set (Fin p × Fin q))) (A : Finset (Fin p)) (B : Finset (Fin q)),
        IsSymmetric g ρ A B → α * p ≤ A.card → α * q ≤ B.card → ρ.Nonconstant g →
        ∀ s : Bool,
          (∃ A₀ ⊆ A, ∃ B₀ ⊆ B, A₀.card < blockHeight p q ∧ B₀.card < blockWidth q ∧
            ρ.Accepts g s (rect A₀ B ∪ rect A B₀)) ∧
          ∀ P, ρ.Accepts g s P →
            ¬ (blockHeight p q ≤ {u | u ∈ A ∧ ∀ v, (u, v) ∉ P}.ncard ∧
              blockWidth q ≤ {v | v ∈ B ∧ ∀ u, (u, v) ∉ P}.ncard) := by sorry
end RandAKR
