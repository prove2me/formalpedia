-- Prove2me | Theorems.hex_00.hex_70.Thm_RecoveryStorage3SUM_Tradeoff_marked_pairs_le
-- name    : RecoveryStorage3SUM.Tradeoff.marked_pairs_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:22:28.285549+00:00
-- url     : https://prove2.me/theorems/00702f3a-476f-57a6-a5e4-edf0c6641547
-- title:
--   Lemma 4.8: at most $|\hat A|$ pairs of $\hat A\times B$ sum to $c$
-- statement:
--   Lemma 4.8, marked-sum case, Section 4.2, p.12.
--
--   Let $\hat A, B\subseteq\mathbb Z$ be finite and $c\in\mathbb Z$. Then
--
--   $$\bigl|\{(a,b)\in\hat A\times B:\ a+b=c\}\bigr|\le|\hat A|.$$
--
--   In the proof of Lemma 4.8 the expansion reads, for each $a\in\hat A$, the bucket $B_{(r-a)\bmod p}$. A value read whose sum $a+b$ is marked must, in a clean run, equal $c$. The bound shows there are at most $|\hat A|$ such reads, and $|\hat A|\le|M_r|$ by Observation 4.5. Together with the at most $|M_r|$ unmarked reads, the expansion reads at most $2|M_r|$ values.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Lemma 4.8 and its proof (marked case), p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.8 (marked-sum case), p.12: in a clean run every marked sum read by the expansion
equals `c`, and for each `a ∈ Â` there is at most one `b` with `a + b = c`; hence there are at
most `|Â|` pairs `(a, b) ∈ Â × B` with `a + b = c`. -/
theorem marked_pairs_le (Ahat B : Finset ℤ) (c : ℤ) :
    ((Ahat ×ˢ B).filter (fun x => x.1 + x.2 = c)).card ≤ Ahat.card := by sorry

end RecoveryStorage3SUM.Tradeoff
