-- Prove2me | Theorems.hex_43.hex_04.Thm_CatalyticNC2_balanced_order
-- name    : CatalyticNC2.balanced_order
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T08:15:31.811595+00:00
-- url     : https://prove2.me/theorems/430448f1-c673-583c-8c79-6a7b6be31f58
-- title:
--   Lemma 2.1 (Balanced-Order Lemma): a cyclic order whose half-arcs are unions of at most 64 intervals
-- statement:
--   This is the combinatorial part of the Balanced-Order Lemma.
--
--   Let $w$ be a natural number and let $X\subseteq\{0,\dots,w-1\}$ be a set of positions whose size $N=|X|$ is odd. Suppose $X$ is a union of at most $64$ physical intervals, that is, of $64$ possibly empty blocks of consecutive positions. Then there is a listing $\sigma(0),\dots,\sigma(N-1)$ of the elements of $X$ without repetition such that, for every start index $q<N$, the arc
--
--   $$\bigl\{\sigma\bigl((q+i)\bmod N\bigr):0\le i<\tfrac{N-1}{2}\bigr\}$$
--
--   of $(N-1)/2$ cyclically consecutive elements is a union of at most $64$ physical intervals.
--
--   The lemma lets a set of matrix positions be split, around any pivot, into two halves that are no more fragmented than the set itself, which keeps the tables of the catalytic algorithm of bounded dimension at every level of recursion.
--
--   **Formalization Note** The source also asserts that the ordering can be constructed in $O(\log w)$ clean space and polynomial time; that clause is not part of this statement. When $N=1$ the arcs are empty.
-- source:
--   Ryan Williams (proofs by GPT and Claude, most writing by Gemini), NC2 is in Almost Catalytic Logspace, note dated December 13, 2026, https://people.csail.mit.edu/rrw/ai-findings/catalytic-logspace-circuits.pdf, p. 4, Lemma 2.1 (first sentence)

import Mathlib
import Definitions.hex_8b.hex_ee.Def_CatalyticNC2_Intervals

namespace CatalyticNC2

theorem balanced_order (w : ℕ) (X : Finset ℕ) (hX : X ⊆ Finset.range w)
    (hodd : Odd X.card) (hK : IsUnionOfIntervals 64 X) :
    ∃ σ : ℕ → ℕ, IsCyclicOrder σ X ∧
      ∀ q < X.card, IsUnionOfIntervals 64 (cyclicArc σ X.card q ((X.card - 1) / 2)) := by sorry

end CatalyticNC2
