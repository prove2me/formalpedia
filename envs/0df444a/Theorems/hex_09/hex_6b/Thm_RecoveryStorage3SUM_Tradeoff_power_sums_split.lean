-- Prove2me | Theorems.hex_09.hex_6b.Thm_RecoveryStorage3SUM_Tradeoff_power_sums_split
-- name    : RecoveryStorage3SUM.Tradeoff.power_sums_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:36.116367+00:00
-- url     : https://prove2.me/theorems/096b299a-d25e-55dd-819f-f11c4716978a
-- title:
--   Section 5.3: $\sum_{u\in[p]}S_e[u]=\sum_{a\in A}a^e$
-- statement:
--   Residue-split power sums, Section 5.3 (Computing the check), p.15.
--
--   Let $A\subseteq\mathbb Z$ be finite, $p>0$ and $e\in\mathbb N$. For $u\in[p]$ let
--
--   $$S_e[u]=\sum_{a\in A,\ a\equiv u\ (\mathrm{mod}\ p)}a^e.$$
--
--   Then
--
--   $$\sum_{u=0}^{p-1}S_e[u]=\sum_{a\in A}a^e.$$
--
--   The check of Section 5.3 uses the arrays $S_0,S_1,S_2$ (and $T_0,T_1,T_2$ for $B$). $S_0[u]$ is the number of elements of $A$ with residue $u$, $S_1[u]$ their sum, and $S_2[u]$ the sum of their squares. The identity says that every element contributes to exactly one entry, which is why one scan of $A$ computes all three arrays in $O(n+p)$ time.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Computing the check (definition of S_e[u], T_e[u]; 'One scan of A and one scan of B compute these six arrays in O(n+p) time'), p.15

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.3, p.15: the arrays `S_e[u] = ∑_{a ∈ A, a ≡ u (mod p)} a^e`, `u ∈ [p]`, split the
power sum of `A` by residue: `∑_{u ∈ [p]} S_e[u] = ∑_{a ∈ A} a^e` (each element is counted in exactly
one bucket, so one scan of `A` fills all of `S_0, S_1, S_2`). -/
theorem power_sums_split (A : Finset ℤ) (p : ℤ) (hp : 0 < p) (e : ℕ) :
    ∑ u ∈ Finset.Ico 0 p, ∑ a ∈ A.filter (fun a => a % p = u), a ^ e = ∑ a ∈ A, a ^ e := by sorry

end RecoveryStorage3SUM.Tradeoff
