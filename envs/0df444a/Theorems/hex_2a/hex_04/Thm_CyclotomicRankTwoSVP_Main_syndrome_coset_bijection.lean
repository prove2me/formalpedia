-- Prove2me | Theorems.hex_2a.hex_04.Thm_CyclotomicRankTwoSVP_Main_syndrome_coset_bijection
-- name    : CyclotomicRankTwoSVP.Main.syndrome_coset_bijection
-- status  : Open
-- author  : @axhoover
-- created : 2026-12-06T03:34:23.583239+00:00
-- url     : https://prove2.me/theorems/2a04c86f-d695-5bd5-b307-50b1da7b534d
-- title:
--   Syndrome coset bijection (structural half of Lemma 3.3)
-- statement:
--   Fix an odd prime $q$ and an integer $k$ with $1 \le k$ and $2k \le q$. Work in the $q$-th cyclotomic field $K = \mathbb{Q}(\zeta_q)$ with ring of integers $\mathcal{O}_K = \mathbb{Z}[\zeta_q]$, identifying an integer coefficient vector $z : \mathbb{Z}/q \to \mathbb{Z}$ with the algebraic integer $\mathrm{evalZ}(z) = \sum_{a \in \mathbb{Z}/q} z_a\, \zeta_q^{a} \in \mathcal{O}_K$. The syndrome $\mathrm{syndrome}_k(z) : \mathrm{Fin}\,k \to \mathbb{Z}/q$ collects the first $k$ power sums $\mathrm{syndrome}_k(z)_j = \sum_{a} z_a\, a^{\,j} \bmod q$, and $\mathrm{coeffSum}(z) = \sum_a z_a \in \mathbb{Z}$.
--
--   Given a target syndrome $u : \mathrm{Fin}\,k \to \mathbb{Z}/q$ and a target coefficient sum $h' \in \mathbb{Z}$ satisfying the compatibility condition (the $0$-th syndrome coordinate equals $h' \bmod q$, which is the obvious necessary condition since $\mathrm{syndrome}_k(z)_0 = \mathrm{coeffSum}(z) \bmod q$), the claim is that there exists a representative vector $z_0$ with $\mathrm{syndrome}_k(z_0) = u$ and $\mathrm{coeffSum}(z_0) = h'$ such that $\mathrm{evalZ}$ restricts to a bijection
--
--   $$\{\, z : \mathbb{Z}/q \to \mathbb{Z} \mid \mathrm{syndrome}_k(z) = u \text{ and } \mathrm{coeffSum}(z) = h' \,\} \;\xrightarrow{\ \mathrm{evalZ}\ }\; \{\, v \in K \mid v - \mathrm{evalZ}(z_0) \in I \,\},$$
--
--   where $I = (1-\zeta_q)^k\,\mathcal{O}_K$ is the ideal $\mathrm{idealSet}(q,k)$. That is, the affine set of integer coefficient vectors pinned by the syndrome and coefficient-sum constraints maps bijectively onto a single residue class of $\mathcal{O}_K$ modulo $(1-\zeta_q)^k$. This is the structural (lattice/coset) half of Lemma 3.3; the complementary norm-gap half is proved separately.
-- source:
--   Companion to the mission's Lemma 3.3 (theorem syndrome_coset_gap); this is its first three conjuncts verbatim.

import Mathlib
import Definitions.hex_55.hex_7a.Def_CyclotomicRankTwoSVP_Main_Counting

namespace CyclotomicRankTwoSVP.Main
open scoped BigOperators

theorem syndrome_coset_bijection (q k : ℕ) [Fact q.Prime]
    (hq : Odd q) (hk : 1 ≤ k) (hkq : 2 * k ≤ q) (h' : ℤ)
    (u : Fin k → ZMod q) (hu : compatible k h' u) :
    ∃ z₀ : ZMod q → ℤ, syndrome k z₀ = u ∧ coeffSum z₀ = h' ∧
      Set.BijOn (evalZ (q := q)) {z | syndrome k z = u ∧ coeffSum z = h'}
        {v | v - evalZ z₀ ∈ idealSet q k} := by sorry

end CyclotomicRankTwoSVP.Main
