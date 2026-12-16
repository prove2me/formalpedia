-- Prove2me | Theorems.hex_11.hex_2d.Thm_Family132_xor_tournament_exact_design
-- name    : Family132.xor_tournament_exact_design
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-16T00:50:02.711065+00:00
-- url     : https://prove2.me/theorems/112dd198-6a26-5ba4-8543-a2e3d66bb3d8
-- title:
--   Sharp palette and coherent-set thresholds for the XOR tournament labeling
-- statement:
--   Let $k\ge 1$, write $[k]=\{1,\ldots,k\}$, and let $b(x)$ be the binary length of a natural number, with $b(0)=0$. Put $h=b(k-1)$ and label a pair of distinct vertices by
--   $$
--   \ell(i,j)=b((i-1)\mathbin{\mathrm{XOR}}(j-1)).
--   $$
--   Call a set coherent in an orientation of its pairs if each vertex receives a single common label on all edges entering it from that set. Vertices with no incoming edge impose no restriction. For natural numbers $r,t$ (including zero), say $F(r,t)$ holds if every pair label lies in $[r]$ and every coherent subset in every tournament has size strictly less than $t$.
--
--   The transitive orientation $i\to j$ for $i<j$ admits a coherent set of size $h+1$. Moreover
--   $$
--   F(r,t) \iff r\ge h\ \text{and}\ t\ge h+2.
--   $$
--   For $k=1$ there are no distinct pairs, so the first label constraint is vacuous.
--
--   For a positive integer $M$ with $k=2M^2+1$, put $c=\lceil\sqrt M\rceil$. Let $G(r)$ mean $F(r,h+2)$ together with $\max(r,h+2)^2\le4M$. Then $G(\max(c,h))$ holds exactly when $M\ge57$. In the range $M\ge81$, $G(c)$ holds exactly when $M\ge290$. These are thresholds for this explicit labeling and numerical budget alone. No claim about the full sensitivity separation follows without its other hypotheses and arguments.
-- source:
--   Alexander Richard Towell, Family 132, https://doi.org/10.5281/zenodo.25095302 (v1.1.0). Explicit labeling supplement §2, Lemma A and equality example, https://github.com/piiiico/openai-math-counterexamples/blob/c40c3407cd1d151546469d1060d94326251a7d94/rows/132/explicit_labelling/PROOF.md . Parameter audit §§0–2, https://github.com/piiiico/openai-math-counterexamples/pull/58 . Synthesis of the explicit example and the two criteria. AI assistance from Claude and OpenAI Codex.

import Mathlib

theorem Family132.xor_tournament_exact_design (k : ℕ) (hk : 0 < k) :
    let h := Nat.size (k - 1)
    let lab := fun i j : ℕ => Nat.size ((i - 1) ^^^ (j - 1))
    let inc := fun (S : Finset ℕ) (R : ℕ → ℕ → Prop) =>
      ∀ j ∈ S, ∃ a : ℕ, ∀ i ∈ S, R i j → lab i j = a
    let fits := fun r t : ℕ =>
      (∀ i j : ℕ, 1 ≤ i → i ≤ k → 1 ≤ j → j ≤ k → i ≠ j →
        1 ≤ lab i j ∧ lab i j ≤ r) ∧
      (∀ (S : Finset ℕ) (R : ℕ → ℕ → Prop),
        (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) →
        ((∀ i ∈ S, ¬ R i i) ∧
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i j ∨ R j i) ∧
          (∀ i ∈ S, ∀ j ∈ S, R i j → ¬ R j i)) →
        inc S R → S.card < t)
    (∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i ∧ i ≤ k) ∧
      inc S (· < ·) ∧ S.card = h + 1) ∧
    (∀ r t : ℕ, fits r t ↔ h ≤ r ∧ h + 2 ≤ t) ∧
    (∀ M : ℕ, 0 < M → k = 2 * M ^ 2 + 1 →
      let c := Nat.sqrt (M - 1) + 1
      let good := fun r : ℕ => fits r (h + 2) ∧ (max r (h + 2)) ^ 2 ≤ 4 * M
      (good (max c h) ↔ 57 ≤ M) ∧
      (81 ≤ M → (good c ↔ 290 ≤ M))) := by sorry
