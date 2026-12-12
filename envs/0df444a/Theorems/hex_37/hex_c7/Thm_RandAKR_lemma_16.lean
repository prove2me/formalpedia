-- Prove2me | Theorems.hex_37.hex_c7.Thm_RandAKR_lemma_16
-- name    : RandAKR.lemma_16
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:25:34.277575+00:00
-- url     : https://prove2.me/theorems/37c7f817-5ebd-52a7-9e4f-9e156fe4cac0
-- title:
--   Lemma 16 — the detaching sign is constant from the chosen block onward
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   **The chain.** While fewer than $q/2$ columns have been detached, let $U_w$ be the full $a\times w$ block together with the full rectangle on the remaining free lines, with both cross rectangles empty. Take the least $w\ge b$ for which either sign accepts $U_w$, and detach this block on a sign accepting it: there the block is full and its cross rectangles to later lines are empty, and on the opposite sign the values are complementary. Call the terminal rectangle $W$.
--
--   For each sign $s$, $M_s$ is a minterm (inclusion-minimal positive input) of that sign contained in the positive completion obtained by filling $W$. For a block $D$, let $e(D)$ be the number of cells of the two minterms on the rows or columns of $D$, counted separately for each minterm. A block is *standard* if it has width exactly $b$.
--
--   There is $\delta>0$ such that, whenever $T\le\delta\,p\sqrt q$, the following holds in every chain. Let $A$ be a block minimizing $e(A)$ among the first half of the standard blocks. Then
--   $$\text{every block from }A\text{ onward has the same detaching sign as }A .$$
--
--   The standard blocks from $A$ onward are therefore separate components of one completion, to which the swap bound is applied in the proof of Theorem 2.
--
--   **Formalization Note** With $K$ standard blocks, the first half means the first $\lfloor K/2\rfloor$. The statement holds for every admissible choice of the two minterms and for every minimizer $A$. As in the paper, this is a step of a proof by contradiction: Theorem 2 implies that for small $\delta$ no such $g$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 10, Lemma 16, and the choice of A in the paragraph before it

import Mathlib
import Definitions.hex_3a.hex_05.Def_RandAKR_BlockChain

namespace RandAKR
theorem lemma_16 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      ∀ C : BlockSeq p q, C.IsChain g →
      ∀ M : Bool → Set (Fin p × Fin q), (∀ s, C.IsFixedMinterm g s (M s)) →
      ∀ i₀ : Fin C.m, C.InFirstHalf i₀ →
        (∀ i, C.InFirstHalf i → C.incidences M i₀ ≤ C.incidences M i) →
        ∀ i, i₀ ≤ i → C.sign i = C.sign i₀ := by sorry
end RandAKR
