-- Prove2me | Theorems.hex_21.hex_23.Thm_QChernoffMetric_eq_73
-- name    : QChernoffMetric.eq_73
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:57.312662+00:00
-- url     : https://prove2.me/theorems/21239c90-fa8e-5987-b308-2e2f4d8a40d1
-- title:
--   Eq. (73) — qubit $Q_s=(\wp_0^s\wp_1^{1-s}+\bar\wp_0^s\bar\wp_1^{1-s})\cos^2\frac\theta2+(\wp_0^s\bar\wp_1^{1-s}+\bar\wp_0^s\wp_1^{1-s})\sin^2\frac\theta2$
-- statement:
--   For qubit states $\rho_i=(\mathbb 1+\vec r_i\cdot\vec\sigma)/2$, $|\vec r_i|\le1$, with eigenvalues $\wp_i=(1+r_i)/2$, $\bar\wp_i=1-\wp_i$ and $\theta$ the angle between $\vec r_0,\vec r_1$, for every $s\in[0,1]$: $Q_s=\mathrm{tr}\rho_0^s\rho_1^{1-s}=(\wp_0^s\wp_1^{1-s}+\bar\wp_0^s\bar\wp_1^{1-s})\cos^2(\theta/2)+(\wp_0^s\bar\wp_1^{1-s}+\bar\wp_0^s\wp_1^{1-s})\sin^2(\theta/2)$.
--
--   Differences from the source:
--   - encoding: cos²(θ/2), sin²(θ/2) with θ the angle between r₀ and r₁ → c = (1 + r̂₀·r̂₁)/2 and 1 − c; c arbitrary when a Bloch vector is 0; reason: the angle is undefined there, and then the two brackets coincide
--   - encoding: powers ρ^s, ℘^s → matrix and real powers with the same convention 0⁰ = 1; reason: consistent at s ∈ {0, 1} and r = 1
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (73), p. 11

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic
import Definitions.hex_4e.hex_c6.Def_QChernoffMetric_Qubit

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eq. (73)** (arXiv:0708.2343v2, p. 11). For qubit states `ρᵢ = (𝟙 + rᵢ·σ)/2`, `‖rᵢ‖ ≤ 1`, with
eigenvalues `℘ᵢ = (1 + rᵢ)/2`, `℘̄ᵢ = 1 − ℘ᵢ`, and `θ` the angle between `r₀` and `r₁`
(`cos²(θ/2) = (1 + r̂₀·r̂₁)/2`; any value if a Bloch vector vanishes, the two brackets then being
equal), for every `s ∈ [0, 1]`:
`Q_s = tr ρ₀^s ρ₁^{1−s} = (℘₀^s℘₁^{1−s} + ℘̄₀^s℘̄₁^{1−s}) cos²(θ/2) + (℘₀^s℘̄₁^{1−s} + ℘̄₀^s℘₁^{1−s}) sin²(θ/2)`
(real and matrix powers with the same convention `0⁰ = 1`). -/
theorem eq_73 (r₀ r₁ : Vec3) (h₀ : nrm3 r₀ ≤ 1) (h₁ : nrm3 r₁ ≤ 1) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (c : ℝ) (hc : r₀ ≠ 0 → r₁ ≠ 0 → c = (1 + dot3 r₀ r₁ / (nrm3 r₀ * nrm3 r₁)) / 2) :
    let p₀ := (1 + nrm3 r₀) / 2
    let p₁ := (1 + nrm3 r₁) / 2
    trace (mpow (blochState r₀) s * mpow (blochState r₁) (1 - s)) =
      (((p₀ ^ s * p₁ ^ (1 - s) + (1 - p₀) ^ s * (1 - p₁) ^ (1 - s)) * c +
        (p₀ ^ s * (1 - p₁) ^ (1 - s) + (1 - p₀) ^ s * p₁ ^ (1 - s)) * (1 - c) : ℝ) : ℂ) := by sorry

end QChernoffMetric
