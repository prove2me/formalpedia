-- Prove2me | Theorems.hex_2a.hex_f0.Thm_SharpQMix_eq_13
-- name    : SharpQMix.eq_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:48.845596+00:00
-- url     : https://prove2.me/theorems/2af03187-551f-51e6-bc2e-e96fa80f25d3
-- title:
--   Eq. (13) — $\log B-\log(q\sigma)=p\int_0^\infty\frac{dt}{q+pt}P_t$
-- statement:
--   Let $\rho,\sigma$ be density matrices on a finite-dimensional complex Hilbert space with $\sigma>0$, let $0<p<1$, $q=1-p$, $B=p\rho+q\sigma$, and let $P_t=\{\rho>t\sigma\}$ be the spectral projection of $\rho-t\sigma$ onto its strictly positive part. Then $t\mapsto(q+pt)^{-1}P_t$ is integrable on $[0,\infty)$ and
--
--   $$
--   \log B-\log(q\sigma)=p\int_0^\infty dt\,\frac{1}{q+pt}\,P_t .
--   $$
--
--   This layer-cake form of the logarithm difference is the step from which the commutator representation (8) follows.
--
--   Differences from the source:
--   - encoding: matrix-valued integral $\int_0^\infty dt$ → entrywise integrability and entrywise integrals over $(0,\infty)$; reason: a Bochner integral in a finite-dimensional space is computed entrywise, and $\{0\}$ is a null set
--   - encoding: $\log B$, $\log(q\sigma)$ and $P_t=\{\rho>t\sigma\}$ → continuous functional calculus of `Real.log` and of the indicator of $(0,\infty)$; reason: on a finite spectrum both functions are continuous, so `cfc` gives the spectral definitions
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, Eq. (13) (proof of Eq. (8), p. 2), p. 2 (PDF p. 2)

import Mathlib
import Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix

open Matrix MeasureTheory
open scoped ComplexOrder

namespace SharpQMix

/-- **Eq. (13)** (arXiv:2609.39814v1, p. 2). Let `ρ, σ` be density matrices on a finite-dimensional
space with `σ > 0`, let `0 < p < 1`, `q = 1 − p`, `B = pρ + qσ`, and `P_t = {ρ > tσ}`. Then the
matrix-valued map `t ↦ (q + pt)⁻¹ P_t` is integrable on `(0, ∞)` and
`log B − log(qσ) = p ∫₀^∞ dt (q + pt)⁻¹ P_t`; integrals of matrices are taken entrywise. -/
theorem eq_13 {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) (p : ℝ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) (hσpos : σ.PosDef) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ i j : n,
      IntegrableOn (fun t : ℝ => ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * layerProj ρ σ t i j)
          (Set.Ioi 0) ∧
        (matLog ((p : ℂ) • ρ + ((1 - p : ℝ) : ℂ) • σ) - matLog (((1 - p : ℝ) : ℂ) • σ)) i j =
          (p : ℂ) * ∫ t in Set.Ioi (0 : ℝ), ((((1 - p) + p * t : ℝ) : ℂ))⁻¹ * layerProj ρ σ t i j := by sorry

end SharpQMix
