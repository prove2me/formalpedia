-- Prove2me | Theorems.hex_03.hex_93.Thm_RecoveryStorage3SUM_Tradeoff_bucket_sizes
-- name    : RecoveryStorage3SUM.Tradeoff.bucket_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:39:25.922256+00:00
-- url     : https://prove2.me/theorems/0393a1da-a875-57e1-aede-7abf4ff57351
-- title:
--   Section 3.3: $\sum_{r\in[p]}|B_r|=|B|$
-- statement:
--   Residue buckets partition $B$, Section 3.3 (Query), p.9.
--
--   Let $B\subseteq\mathbb Z$ be finite and $p>0$. For $r\in[p]=\{0,\dots,p-1\}$ let $B_r=\{b\in B:\ b\equiv r\pmod p\}$. Then
--
--   $$\sum_{r=0}^{p-1}|B_r|=|B|.$$
--
--   The query phase stores, for each run, the sets $B_r$ for all $r\in[p]$ in an array of size $p$, so that Recover can read the bucket $B_{(r-a)\bmod p}$ directly. Since the buckets partition $B$, the array with its contents takes $O(|B|+p)=O(n+p)$ space and is built by one scan of $B$. This is the $\tilde O(p)$ per-run term in the query time of Section 5.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3.3 ('for each run j the sets B_r := {b in B : b = r mod p_j} for all r in [p_j], stored in an array of size p_j'), p.9; Section 5.1 query time, p.14

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3.3, p.9: the sets `B_r = {b ∈ B : b ≡ r (mod p)}`, `r ∈ [p]`, stored in an array of
size `p`, partition `B`; their sizes sum to `|B|`, so the bucketed array takes `O(n + p)` space. -/
theorem bucket_sizes (B : Finset ℤ) (p : ℤ) (hp : 0 < p) :
    ∑ r ∈ Finset.Ico 0 p, (B.filter (fun b => b % p = r)).card = B.card := by sorry

end RecoveryStorage3SUM.Tradeoff
