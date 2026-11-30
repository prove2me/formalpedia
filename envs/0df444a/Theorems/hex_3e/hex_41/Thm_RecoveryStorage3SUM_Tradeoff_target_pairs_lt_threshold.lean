-- Prove2me | Theorems.hex_3e.hex_41.Thm_RecoveryStorage3SUM_Tradeoff_target_pairs_lt_threshold
-- name    : RecoveryStorage3SUM.Tradeoff.target_pairs_lt_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:42:19.357125+00:00
-- url     : https://prove2.me/theorems/3e41fd92-eec6-59b7-bec5-bb5fa09e926a
-- title:
--   Lemma 4.6 (strict): unmarked pairs summing to $c$ number $<T$
-- statement:
--   Pairs summing to the target number strictly fewer than the heavy threshold, the strict form of the first part of the proof of Lemma 4.6, Section 4.2, p.12.
--
--   Let $A,B,C^\star\subseteq\mathbb Z$ be finite, let $T$ be a positive integer, and let $\mathrm{count}(s)=|\{a\in A: s-a\in B\}|$. Assume every heavy value is marked: $\mathrm{count}(s)\ge T\Rightarrow s\in C^\star$ for all $s$. Let $M$ be a finite set of unmarked pairs of $A\times B$. Then for every target $c$,
--
--   $$\bigl|\{(a,b)\in M:\ a+b=c\}\bigr|<T .$$
--
--   This is the paper's statement that pairs summing to $c$ contribute nothing when $c$ is marked and 'at most $\mathrm{count}(c)<n^\delta\log^2n$' when $c$ is unmarked. It sharpens the non-strict platform theorem `RecoveryStorage3SUM.Tradeoff.target_pairs_le_threshold`.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.6 ('they contribute nothing when c is marked and at most count(c) < n^delta log^2 n when c is unmarked, as an unmarked value is light'), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Strict form of the first part of Lemma 4.6, p.12: if every heavy value is marked
(`count(s) ≥ T → s ∈ C⋆`) and `T > 0`, then among unmarked pairs `M ⊆ A × B` strictly fewer than
`T` sum to `c` (none if `c` is marked, `count(c) < T` if `c` is unmarked). -/
theorem target_pairs_lt_threshold (A B Cstar : Finset ℤ) (M : Finset (ℤ × ℤ)) (c : ℤ) (T : ℕ)
    (hheavy : ∀ s : ℤ, T ≤ (A.filter (fun a => s - a ∈ B)).card → s ∈ Cstar)
    (hM : ∀ x ∈ M, x.1 ∈ A ∧ x.2 ∈ B ∧ x.1 + x.2 ∉ Cstar) (hT : 0 < T) :
    (M.filter (fun x => x.1 + x.2 = c)).card < T := by sorry

end RecoveryStorage3SUM.Tradeoff
