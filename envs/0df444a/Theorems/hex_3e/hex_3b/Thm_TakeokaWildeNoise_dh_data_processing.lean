-- Prove2me | Theorems.hex_3e.hex_3b.Thm_TakeokaWildeNoise_dh_data_processing
-- name    : TakeokaWildeNoise.dh_data_processing
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:03.837348+00:00
-- url     : https://prove2.me/theorems/3e3b957e-6afa-5e28-b182-73b2eab4faee
-- title:
--   Data processing for $D^\varepsilon_H$ (p. 4)
-- statement:
--   For every $\varepsilon\in[0,1]$, every quantum channel $\mathcal N:\mathcal H\to\mathcal K$ and all states $\rho,\sigma$ on $\mathcal H$,
--   $$D^\varepsilon_H(\mathcal N(\rho)\|\mathcal N(\sigma))\le D^\varepsilon_H(\rho\|\sigma),$$
--   where $D^\varepsilon_H(\rho\|\sigma)=-\log\inf_\Lambda\operatorname{Tr}\{\Lambda\sigma\}$ over $0\le\Lambda\le I$ with $\operatorname{Tr}\{\Lambda\rho\}\ge1-\varepsilon$ (Eq. (15)).
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: D^ε_H as a real number → D^ε_H in [0, ∞], with −log 0 = +∞; reason: the infimum is 0 for ε = 1 (Λ = 0) and in other cases; the value is then +∞
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Data processing for D^ε_H (p. 4), p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Frontier18.P01 (Channel)

namespace TakeokaWildeNoise

/-- Data processing for `D^ε_H` (arXiv:1611.09165v1, p. 4): for every `ε ∈ [0, 1]`, every quantum
channel `N : ℓ²(I) → ℓ²(J)` and all states `ρ, σ`, `D^ε_H(N(ρ)‖N(σ)) ≤ D^ε_H(ρ‖σ)`, i.e. the
hypothesis-testing relative entropy (15) satisfies the data-processing inequality (8). -/
theorem dh_data_processing {I J : Type} (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (N : Channel I J)
    (ρ σ : State I) :
    hypTestRelEnt ε (N.val ρ.coefficients) (N.val σ.coefficients) ≤
      hypTestRelEnt ε ρ.coefficients σ.coefficients := by sorry

end TakeokaWildeNoise
