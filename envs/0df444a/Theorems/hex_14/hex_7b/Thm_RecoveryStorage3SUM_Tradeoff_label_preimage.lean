-- Prove2me | Theorems.hex_14.hex_7b.Thm_RecoveryStorage3SUM_Tradeoff_label_preimage
-- name    : RecoveryStorage3SUM.Tradeoff.label_preimage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:33.618256+00:00
-- url     : https://prove2.me/theorems/147bfa9b-c804-51ab-8bf3-e328fed4cfc8
-- title:
--   Claim 4.2: each label $p+j$ has at most two preimages in $[2p]$
-- statement:
--   Label preimages of the padded self-map, proof of Claim 4.2, Section 4.1, p.10.
--
--   Let $p,j\in\mathbb N$ with $j<p$. Then
--
--   $$\{x\in[2p]:\ x\bmod p=j\}=\{j,\ j+p\},$$
--
--   and this set has exactly two elements.
--
--   The padded self-map $G^{(k)}_i:[2p]\to[2p]$ sends every marked pair and every dummy $x$ to the label $p+(x\bmod p)\in[p,2p)$. A label $p+j$ is therefore hit only by points with $x\bmod p=j$, and there are exactly two of them. This is the statement that for $r\notin[p]$, $f^{-1}(r)$ has at most two preimages, which bounds the label contribution to the collision probability $q(f)$ by $1/p$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Claim 4.2 ('for r not in [p], f^{-1}(r) has at most two preimages'), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 4.2, p.10: a diverted point `x ∈ [2p]` is sent to the label `p + (x mod p)`, so
the label `p + j` (`j < p`) can only be hit by the points `x ∈ [2p]` with `x mod p = j`, which are
exactly `j` and `j + p`: at most two preimages (one dummy and one marked pair). -/
theorem label_preimage (p j : ℕ) (hj : j < p) :
    (Finset.range (2 * p)).filter (fun x => x % p = j) = {j, j + p} ∧
    ((Finset.range (2 * p)).filter (fun x => x % p = j)).card = 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
