-- Prove2me | Theorems.hex_1a.hex_26.Thm_CarbonPricingTraffic_strictly_monotone_matrix_strongly_monotone
-- name    : CarbonPricingTraffic.strictly_monotone_matrix_strongly_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:27:57.692064+00:00
-- url     : https://prove2.me/theorems/1a26fa82-3639-52d2-98c2-b5f69d8814c2
-- title:
--   A strictly monotone matrix is strongly monotone (finite dimensions)
-- statement:
--   Let $\iota$ be a finite index set, for example the set of paths of a traffic network, and let $A=(A_{p,q})_{p,q\in\iota}$ be a real matrix, not necessarily symmetric. Suppose $A$ is **strictly monotone**:
--
--   $$
--   \langle z,Az\rangle=\sum_{p}z_p\sum_qA_{p,q}z_q>0\qquad\text{for every nonzero }z\in\mathbb R^\iota .
--   $$
--
--   **Claim.** $A$ is then **strongly monotone**: there is a constant $m>0$ such that
--
--   $$
--   \langle z,Az\rangle\;\ge\;m\sum_p z_p^2\qquad\text{for all }z\in\mathbb R^\iota .
--   $$
--
--   In finite dimensions the two notions coincide for linear maps; strong monotonicity is the hypothesis of the strongly monotone version of Lemma 4.1 of the source (p. 25). Travel times $\tau(x)=Ax+b$ with strictly monotone $A$ therefore have equilibria that are unique and depend Lipschitz-continuously on the carbon price, with constant $\|g\|_2/m$. This is a basic tool for the extension beyond separable travel times named in Section 7.
--
--   **Formalization Note.** The statement is for an arbitrary finite type $\iota$, so it applies to path flows, edge flows, or commodity–edge flows alike. When $\iota$ is empty, any $m>0$ works.
-- source:
--   Standard finite-dimensional fact (e.g. Facchinei and Pang, Finite-Dimensional Variational Inequalities and Complementarity Problems, Vol. I, Section 2.3, monotonicity notions for affine maps); used for the strongly monotone Lemma 4.1 of Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25, and the Section 7 (p. 40) extension beyond separable travel times

import Mathlib

namespace CarbonPricingTraffic

/-- **A strictly monotone matrix is strongly monotone** (finite-dimensional linear algebra; used
for the strongly monotone version of Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25, and for the extension beyond
separable piecewise-affine travel times named in Section 7, p. 40). Let `ι` be a finite index
set and `A : ι × ι → ℝ` a real matrix with `⟨z, A z⟩ = ∑_p z_p ∑_q A_{p,q} z_q > 0` for every
nonzero `z ∈ ℝ^ι` (not necessarily symmetric). Then there is `m > 0` with
`⟨z, A z⟩ ≥ m ∑_p z_p²` for all `z ∈ ℝ^ι`. -/
theorem strictly_monotone_matrix_strongly_monotone {ι : Type} [Fintype ι] (A : ι → ι → ℝ)
    (hA : ∀ z : ι → ℝ, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : ι → ℝ, m * ∑ p, z p ^ 2 ≤ ∑ p, z p * ∑ q, A p q * z q := by sorry

end CarbonPricingTraffic
