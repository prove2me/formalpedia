-- Prove2me | Theorems.hex_15.hex_ef.Thm_Family132_xor_incoming_label_card_bound
-- name    : Family132.xor_incoming_label_card_bound
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T06:01:00.242081+00:00
-- url     : https://prove2.me/theorems/15ef5247-c3ad-5be4-9b56-245668b2c214
-- title:
--   The XOR bit-length labeling bounds constant-incoming-label subsets in tournaments
-- statement:
--   Let $S\subseteq\{1,\ldots,k\}$ be finite. Orient every edge between distinct vertices of $S$ in exactly one direction. Label an edge between $i$ and $j$ by the bit length of $(i-1)\operatorname{XOR}(j-1)$, with bit length zero at zero.
--
--   Suppose all edges entering any given vertex of $S$ have the same label. This condition is vacuous at a vertex with no incoming edge. Then
--   $$
--   |S|\le \operatorname{bitlength}(k-1)+1.
--   $$
--
--   This is Lemma A of the Towell and Claude explicit-labeling supplement, formalized by Alexander Richard Towell with substantial OpenAI Codex assistance. Pico independently checked finite cases. The labeling is for OpenAI's sensitivity and block-sensitivity construction. [Merged Lean proof](https://github.com/piiiico/openai-math-counterexamples/pull/51)
-- source:
--   https://github.com/piiiico/openai-math-counterexamples/blob/c40c3407cd1d151546469d1060d94326251a7d94/rows/132/lean/Proof.lean#L170 (one-based form of Lemma A of the explicit-labeling supplement)

import Mathlib

theorem Family132.xor_incoming_label_card_bound {k : ℕ} {S : Finset ℕ} {R : ℕ → ℕ → Prop}
    (tournament :
      (∀ i ∈ S, ¬ R i i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧
      (∀ i ∈ S, ∀ j ∈ S, R i j → ¬ R j i))
    (vertices : ∀ i ∈ S, 1 ≤ i ∧ i ≤ k)
    (incoming : ∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, R i j →
      Nat.size ((i - 1) ^^^ (j - 1)) = a) :
    S.card ≤ Nat.size (k - 1) + 1 := by sorry
