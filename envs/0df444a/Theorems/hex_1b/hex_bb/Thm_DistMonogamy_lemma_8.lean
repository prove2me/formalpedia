-- Prove2me | Theorems.hex_1b.hex_bb.Thm_DistMonogamy_lemma_8
-- name    : DistMonogamy.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:51:50.396206+00:00
-- url     : https://prove2.me/theorems/1bbb9727-f5d2-5b65-8cd9-7f88de7e935d
-- title:
--   Lemma 8 (robust upper bound on the extendibility): $\rho^{q/(p+q)}_{AB}\notin\overline{\mathrm{Ext}}(p',q')$ when $p'/q'>p/q$
-- statement:
--   Let $q\ge1$, $p\ge0$, $\lambda=q/(p+q)$, and let $p'\ge q'\ge1$ with $p'/q'>p/q$. Then the state $\rho^\lambda_{AB}$ of Eq. (1), with input dimension $d\ge2$, is not in the closure $\overline{\mathrm{Ext}}(p',q')$ of the set of all $(p',q')$-extendible states on $A\otimes B=\mathbb C^d\otimes(\mathbb C^d\oplus\mathbb C)$.
--
--   Differences from the source:
--   - generalization: (p, q) with λ = q/(p+q), implicitly p ≥ q ≥ 1 as in Definition 2 → q ≥ 1 and any p ≥ 0; reason: the statement uses (p, q) only through λ = q/(p+q), and Proposition 9 gives the conclusion for every λ > q'/(p'+q'); p ≥ q gives the paper's case
--   - reading: (p′, q′)-extendible states (Definition 2) → 1 ≤ q' and q' ≤ p'; reason: Definition 2's domain p ≥ q with q-subsets, q ≥ 1
--   - encoding: p′/q′ > p/q; closure of Ext(p′,q′) → p * q' < p' * q; closure in the matrix space of ℂ^d ⊗ (ℂ^d ⊕ ℂ) (entrywise topology); reason: q, q' ≥ 1, so cross-multiplying is equivalent; all norms on a finite-dimensional space give the same closure
--   - reading: d = dim A (no lower bound printed) → 2 ≤ d; reason: the statement is about extracting an EPR pair with A and the paper's bounds divide by d − 1; at d = 1, ρ^λ is a classical state that a channel can prepare outright, so the statement fails; d ≥ 2 is the implicit standing assumption
--   - encoding: (p,q)-extension with arbitrary finite-dimensional B_i (Definition 2) → PQExtendible with B_i = ℂ^{m i}, m arbitrary; reason: every finite-dimensional system is ℂ^m for some m
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 8, p. 3

import Mathlib
import Definitions.hex_5d.hex_a2.Def_DistMonogamy_Extendible
import Definitions.hex_f1.hex_85.Def_DistMonogamy_Erasure

set_option autoImplicit false

namespace DistMonogamy

/-- Lemma 8 (Robust upper bound on the extendibility), arXiv:2607.08591v2, p. 3. Let
`λ = q/(p+q)` (`q ≥ 1`) and let `p' ≥ q' ≥ 1` with `p'/q' > p/q`. Then `ρ^λ_{AB}` (input
dimension `d ≥ 2`) is not in the closure `Ext‾(p',q')` of the set of `(p',q')`-extendible
states on `A ⊗ B = ℂ^d ⊗ (ℂ^d ⊕ ℂ)`. -/
theorem lemma_8 (p q p' q' : ℕ) (hq : 1 ≤ q) (hq' : 1 ≤ q') (hq'p' : q' ≤ p')
    (hratio : p * q' < p' * q) (d : ℕ) (hd : 2 ≤ d) :
    rhoLam d ((q : ℝ) / (p + q)) ∉ closure (Ext p' q' (Fin d) (Fin d ⊕ Unit)) := by sorry

end DistMonogamy
