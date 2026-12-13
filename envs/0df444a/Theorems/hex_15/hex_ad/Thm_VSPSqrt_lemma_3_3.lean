-- Prove2me | Theorems.hex_15.hex_ad.Thm_VSPSqrt_lemma_3_3
-- name    : VSPSqrt.lemma_3_3
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T19:39:40.685254+00:00
-- url     : https://prove2.me/theorems/15ad269e-c854-546f-9316-1a7ec9055c56
-- title:
--   Lemma 3.3 — harmonic truncation
-- statement:
--   Let $n\ge4$ be even and $J\ge1$. Let $\mathsf T=(A_i\times B_i)$ be a complete partition of $S^{n-1}\times\{\text{subspaces}\}$ into at most $2^d$ measurable rectangles. Let $\psi(x,H)\in\{-1,1\}$ be constant on each rectangle. Then
--   $$\mathrm{Adv}(\psi)\le\frac12\sum_{\substack{1\le k\le J\\ k\text{ odd}}}\bigl|\mathbb E_{\mu_0}[\psi K_k]\bigr|+\frac12\sqrt{2^d\,\mathfrak a_{J+1}} .$$
--   Here $\mu_0=\sigma_{\rm u}\otimes\nu$, and $\mathrm{Adv}(\psi)=(\mathbb E_{\mu_+}\psi-\mathbb E_{\mu_-}\psi)/4$ is the advantage under the fair promise law.
--
--   This reduces a protocol's advantage to its correlations with the low-degree zonal kernels $K_k$.
-- source:
--   C. Wang, "Tight Bounds on the Randomized Communication Complexity of Vector-in-Subspace", arXiv:2610.30052 (2026), https://arxiv.org/abs/2610.30052, Section 3.1, Lemma 3.3, eq. (3.8), p. 9

import Mathlib
import Definitions.hex_a3.hex_30.Def_VSPSqrt_Sphere

open MeasureTheory ProbabilityTheory Complex

namespace VSPSqrt
theorem lemma_3_3 (n d J : ℕ) (hn : Even n) (hn4 : 4 ≤ n) (hJ : 1 ≤ J)
    (T : RectPartition (Sphere n) (Submodule ℝ (Vec n)) d)
    (ψ : Sphere n × Submodule ℝ (Vec n) → ℝ)
    (hψ : ∀ i, ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ ∀ x ∈ T.A i, ∀ H ∈ T.B i, ψ (x, H) = c) :
    adv n ψ ≤
      (1 / 2) * ∑ k ∈ (Finset.Icc 1 J).filter Odd,
          |∫ q, ψ q * Kk n k q.1 q.2 ∂(mu0 n)| +
        (1 / 2) * Real.sqrt (2 ^ d * aCoef n (J + 1)) := by sorry
end VSPSqrt
