-- Prove2me | Theorems.hex_23.hex_ae.Thm_RecoveryStorage3SUM_Tradeoff_target_pairs_le_threshold
-- name    : RecoveryStorage3SUM.Tradeoff.target_pairs_le_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:27.383494+00:00
-- url     : https://prove2.me/theorems/23ae91d2-87c4-5146-955f-d061afda524a
-- title:
--   Lemma 4.6: unmarked pairs summing to $c$ number at most the heavy threshold
-- statement:
--   Pairs summing to the target contribute at most the heavy threshold, from the proof of Lemma 4.6, Section 4.2, p.12.
--
--   Let $A,B,C^\star\subseteq\mathbb Z$ be finite, let $T\in\mathbb N$, and for $s\in\mathbb Z$ let $\mathrm{count}(s)=|\{a\in A: s-a\in B\}|$. Assume that every heavy value is marked:
--
--   $$\mathrm{count}(s)\ge T\ \Longrightarrow\ s\in C^\star\qquad\text{for all }s\in\mathbb Z.$$
--
--   Let $M$ be a finite set of unmarked pairs, i.e. every $(a,b)\in M$ has $a\in A$, $b\in B$ and $a+b\notin C^\star$. Then for every target $c$,
--
--   $$\bigl|\{(a,b)\in M:\ a+b=c\}\bigr|\le T .$$
--
--   The pairs summing to $c$ contribute nothing when $c$ is marked. When $c$ is unmarked they contribute at most $\mathrm{count}(c)<T$, since an unmarked value is light. With $T=n^\delta\log^2n$ and $M=M_r$ this is the first half of the split in the proof of Lemma 4.6.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('Pairs summing to c contribute at most n^delta log^2 n, since they contribute nothing when c is marked and at most count(c) < n^delta log^2 n when c is unmarked, as an unmarked value is light'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.6, first part, p.12: if every heavy value is marked (`count(s) ≥ T`
implies `s ∈ C⋆`), then among unmarked pairs `M ⊆ A × B` at most `T` sum to `c`: none when `c`
is marked, and at most `count(c) < T` when `c` is unmarked, as an unmarked value is light. -/
theorem target_pairs_le_threshold (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ) (T : ℕ)
    (hheavy : ∀ s : ℤ, T ≤ (A.filter (fun a => s - a ∈ B)).card → s ∈ Cstar)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar) :
    (M.filter (fun x => x.1 + x.2 = c)).card ≤ T := by sorry

end RecoveryStorage3SUM.Tradeoff
