-- Prove2me | Theorems.hex_0d.hex_5f.Thm_StabPolytopeMagic_eq_11
-- name    : StabPolytopeMagic.eq_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:25.155579+00:00
-- url     : https://prove2.me/theorems/0d5fe690-9100-58bf-8801-965544adbcc3
-- title:
--   Eq. (11) — Gaussian gauge $\Omega(d^2/\log d)\le\mathbb E\|G\|_{K_n}\le O(d^2)$
-- statement:
--   Let $d=2^n$ and let $G$ be a standard Gaussian vector in the traceless Hermitian space with the Hilbert–Schmidt inner product. Then
--   $$\Omega\Big(\frac{d^2}{\log d}\Big)\le\mathbb E\|G\|_{K_n}\le O(d^2)\qquad(11),$$
--   where $\|\cdot\|_{K_n}$ is the gauge of $K_n$. Explicitly, the expectation is finite and there are $c,C>0$ with $c\,d^2/\log d\le\mathbb E\|G\|_{K_n}\le C d^2$ for every $n\ge1$.
--
--   Differences from the source:
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
--   - reading: Eq. (11) with O(·)/Ω(·) ("constants independent of the system size", p. 2) → explicit constants c, C > 0 chosen before n, with the bounds for every n ≥ 1; reason: the paper's asymptotic convention (p. 2); all quantities are positive and finite for n ≥ 1, so the uniform form is equivalent to the eventual one
--   - encoding: log d, log² d → Real.log d (natural logarithm) and (Real.log d)^2; reason: the base of the logarithm only changes the constants; log² d is the square of log d (page image)
--   - encoding: E‖G‖_{K_n} → the Bochner integral of the gauge against stdGaussian on Coord n, together with its integrability; reason: the integrability conjunct makes the expectation the real one rather than the junk value 0 of a non-integrable function
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (11), p. 3

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (11), arXiv:2609.03944v3, p. 3. For a standard Gaussian vector `G` in the traceless Hermitian
space (Hilbert–Schmidt inner product), `Ω(d²/log d) ≤ E‖G‖_{K_n} ≤ O(d²)`, with `‖·‖_{K_n}` the
gauge of `K_n`; the expectation is finite. -/
theorem eq_11 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Integrable (gauge (K n)) (ProbabilityTheory.stdGaussian (Coord n)) ∧
      c * ((2 : ℝ) ^ n) ^ 2 / Real.log ((2 : ℝ) ^ n) ≤
        ∫ G, gauge (K n) G ∂(ProbabilityTheory.stdGaussian (Coord n)) ∧
      ∫ G, gauge (K n) G ∂(ProbabilityTheory.stdGaussian (Coord n)) ≤
        C * ((2 : ℝ) ^ n) ^ 2 := by sorry

end StabPolytopeMagic
