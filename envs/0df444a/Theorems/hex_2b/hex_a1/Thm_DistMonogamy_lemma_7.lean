-- Prove2me | Theorems.hex_2b.hex_a1.Thm_DistMonogamy_lemma_7
-- name    : DistMonogamy.lemma_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:37.265422+00:00
-- url     : https://prove2.me/theorems/2ba15503-9c65-5996-b768-78f385984af6
-- title:
--   Lemma 7 (lower bound on the extendibility): $\rho^{q/(p+q)}_{AB}$ is $(p,q)$-extendible
-- statement:
--   Let $1\le q\le p$ and $d\ge1$. The state $\rho^\lambda_{AB}$ of Eq. (1) (input dimension $d$) with transmission probability $\lambda=q/(p+q)$ is $(p,q)$-extendible.
--
--   Differences from the source:
--   - reading: Definition 2: (p,q)-extendible 'with p ≥ q', processed q-subsets S ⊆_q [p+q] → 1 ≤ q and q ≤ p; reason: Definition 2 is stated for p ≥ q, and its q-subsets are the processed groups of extension systems, so q ≥ 1 (the paper's k-extendibility is the case (k−1, 1))
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
--   - reading: ρ^λ_AB for the input system A of the erasure channel (no dimension printed) → 1 ≤ d; reason: a system has dimension at least 1; at d = 0 there is no state at all
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 7, p. 3

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

namespace DistMonogamy

/-- Lemma 7 (Lower bound on the extendibility), arXiv:2607.08591v2, p. 3. The state `ρ^λ_{AB}`
of Eq. (1) (input dimension `d ≥ 1`) with transmission probability `λ = q/(p+q)` is
`(p,q)`-extendible. -/
theorem lemma_7 (p q : ℕ) (hq : 1 ≤ q) (hqp : q ≤ p) (d : ℕ) (hd : 1 ≤ d) :
    PQExtendible p q (rhoLam d ((q : ℝ) / (p + q))) := by sorry

end DistMonogamy
