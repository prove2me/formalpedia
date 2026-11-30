-- Prove2me | Theorems.hex_28.hex_0c.Thm_RecoveryStorage3SUM_Tradeoff_label_collision_k
-- name    : RecoveryStorage3SUM.Tradeoff.label_collision_k
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:15.238332+00:00
-- url     : https://prove2.me/theorems/280cbde4-af21-5496-9259-46f6ee29713e
-- title:
--   Claim 4.2 generalized: labels with $\le k$ preimages contribute $\le k^2/4p$, with equality at $k$
-- statement:
--   The label contribution to the collision probability with at most $k$ preimages per label, with its equality case: a generalization and sharpness statement for the proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $p\ge1$ and $k\in\mathbb N$, and let $m(r)\in\mathbb N$ for $r\in[p,2p)$ satisfy $m(r)\le k$. Then
--
--   $$\sum_{r=p}^{2p-1}\Bigl(\frac{m(r)}{2p}\Bigr)^2\le\frac{k^2}{4p},$$
--
--   with equality if $m(r)=k$ for every $r\in[p,2p)$.
--
--   In Claim 4.2, $m(r)=|f^{-1}(r)|$ for a label $r$ of the padded map $f=G^{(k)}_i$. Each label has at most two preimages (one dummy and one marked pair), so $k=2$ and the bound is the term $1/p$ of $q(f)\le1/p+\sum_rd_{i,r}^2/4p^2$. The equality case shows that, for this padding scheme, the $1/p$ term is attained when every label receives two preimages.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Claim 4.2 and its proof ('for r not in [p], f^{-1}(r) has at most two preimages (one dummy and one marked pair)'), p.10 (generalized to k preimages, with equality case)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Generalization and sharpness of the label bound in Claim 4.2, p.10: if every label
`r ∈ [p, 2p)` has at most `k` preimages, the labels contribute at most `k² / (4p)` to the
collision probability, with equality when every label has exactly `k` preimages. For `k = 2`
this is the `1/p` term of Claim 4.2, and it is attained. -/
theorem label_collision_k (p k : ℕ) (hp : 0 < p) (m : ℕ → ℕ)
    (hm : ∀ r ∈ Finset.Ico p (2 * p), m r ≤ k) :
    (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) ≤ (k : ℝ) ^ 2 / (4 * p) ∧
      ((∀ r ∈ Finset.Ico p (2 * p), m r = k) →
        (∑ r ∈ Finset.Ico p (2 * p), ((m r : ℝ) / (2 * p)) ^ 2) = (k : ℝ) ^ 2 / (4 * p)) := by sorry

end RecoveryStorage3SUM.Tradeoff
