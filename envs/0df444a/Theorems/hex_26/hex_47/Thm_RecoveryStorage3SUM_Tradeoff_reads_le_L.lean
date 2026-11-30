-- Prove2me | Theorems.hex_26.hex_47.Thm_RecoveryStorage3SUM_Tradeoff_reads_le_L
-- name    : RecoveryStorage3SUM.Tradeoff.reads_le_L
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:04:53.335523+00:00
-- url     : https://prove2.me/theorems/264705e9-6c61-5234-89ae-0cb0b1d47f61
-- title:
--   Lemma 4.8: in a clean run with small $M_r$, at most $L$ entries are read
-- statement:
--   Lemma 4.8 (expansion work cap), p.12.
--
--   Fix a target $c$ and a clean run. Let $\widehat A$ be the discovered first coordinates, $M=M_r$ the unmarked pairs of the residue class, and $S$ the pairs read by the expansion. Suppose that
--
--   1. every read pair has its first coordinate in $\widehat A$;
--   2. every read pair lies in $M$ or sums to $c$ (clean run);
--   3. $|\widehat A|\le|M|$ (Observation 4.5);
--   4. $|M|\le2n^{\delta}\log^2 n$ (Lemma 4.6);
--   5. $L\ge6n^{\delta}\log^2 n$.
--
--   Then the expansion reads at most $L$ entries:
--
--   $$|S|\le L.$$
--
--   Hence the reading cap (line 7 of Algorithm 2) never stops the expansion in such a run.
--
--   **Formalization Note** The proof reuses `Tradeoff.expansion_reads` ($|S|\le2|M|$).
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, Lemma 4.8 and its proof, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Lemma 4.8, p.12: in a clean run with `|M_r| ≤ 2 n^δ log² n`, the expansion reads at most `L`
entries (with `L ≥ 6 n^δ log² n`): the reads are at most `2 |M_r| ≤ 4 n^δ log² n ≤ L`. -/
theorem reads_le_L (S M : Finset (ℤ × ℤ)) (Ahat : Finset ℤ) (c : ℤ) (n δ L : ℝ)
    (hS : ∀ x ∈ S, x.1 ∈ Ahat) (hsplit : ∀ x ∈ S, x ∈ M ∨ x.1 + x.2 = c)
    (hA : Ahat.card ≤ M.card) (hM : (M.card : ℝ) ≤ 2 * n ^ δ * Real.log n ^ 2)
    (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) :
    (S.card : ℝ) ≤ L := by sorry

end RecoveryStorage3SUM.Tradeoff
