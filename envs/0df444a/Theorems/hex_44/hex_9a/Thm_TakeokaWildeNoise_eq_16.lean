-- Prove2me | Theorems.hex_44.hex_9a.Thm_TakeokaWildeNoise_eq_16
-- name    : TakeokaWildeNoise.eq_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:08.157979+00:00
-- url     : https://prove2.me/theorems/449a7e49-b0e5-5d5d-b0ea-ba33c01151dc
-- title:
--   Eq. (16), first relation — hypothesis-testing bound for adaptive channel discrimination
-- statement:
--   For every $\varepsilon\in[0,1]$, every pair of environment-parametrized channels with environments $\theta_1,\theta_2$ (common unitary), and every adaptive strategy with $M\ge1$ calls,
--   $$D^\varepsilon_H\big(p_{\hat X|X}(\cdot|x_1)\big\|p_{\hat X|X}(\cdot|x_2)\big)\le D^\varepsilon_H\big(\theta_1^{\otimes M}\big\|\theta_2^{\otimes M}\big).$$
--
--   Differences from the source:
--   - encoding: Hilbert spaces H_A, H_B, H_E, H_E′, H_{R_i} (arbitrary, possibly infinite-dimensional), density operators, quantum channels → ℓ²(I) for an arbitrary index type I : Type, operators as coefficient arrays Matrix I I ℂ; states, trace class and channels (complex linear on trace class, every finite amplification maps states to states) from the published Dependency50.P33 and Frontier18.P01; unitaries as isometric isomorphisms Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E′) acting by the published boundedConjugation; tensor products as product index types; reason: every Hilbert space has an orthonormal basis and is unitarily equivalent to ℓ²(I); no dimension restriction; the same instances
--   - encoding: M ≥ 1 calls to the channel → M = n + 1 for n : ℕ (AdaptiveStrategy A B n has n interleaved channels); reason: the same set of M
--   - reading: final measurement {Λ^x̂_{R_M B_M}}_x̂ (outcome set not specified) → a POVM indexed by a countable outcome type: Λ^x̂ ≥ 0, every finite partial sum ≤ I, ∑ Λ^x̂ = I entrywise; reason: the paper writes the measurement as a family {Λ^x̂}_x̂ and sums over x̂; continuous outcome sets are not considered (declared outcome-space convention of the mission)
--   - encoding: D(p_{X̂|X}(x̂|x₁)‖p_{X̂|X}(x̂|x₂)) for two probability distributions → D applied to the classical states ∑_x̂ p(x̂)|x̂⟩⟨x̂| on ℓ²(X̂) (diagState); reason: the standard identification used by the first inequality of (14): the measurement is the channel ρ ↦ ∑ Tr(Λ^x̂ρ)|x̂⟩⟨x̂|
--   - encoding: D^ε_H as a real number → D^ε_H in [0, ∞], with −log 0 = +∞; reason: +∞ occurs (e.g. ε = 1)
-- source:
--   M. Takeoka, M. M. Wilde, Optimal estimation and discrimination of excess noise in thermal and amplifier channels, arXiv:1611.09165v1, Eq. (16), p. 4

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_5b.hex_61.Def_TakeokaWildeNoise_Operators
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_dc.hex_93.Def_TakeokaWildeNoise_Adaptive

open scoped ENNReal
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)

namespace TakeokaWildeNoise

/-- Eq. (16), first relation (arXiv:1611.09165v1, p. 4): for every `ε ∈ [0, 1]` and every adaptive
strategy with `M = n + 1` calls to the environment-parametrized channels with environments
`θ₁`, `θ₂`, `D^ε_H(p_{X̂|X}(·|x₁)‖p_{X̂|X}(·|x₂)) ≤ D^ε_H(θ₁^{⊗M}‖θ₂^{⊗M})`. -/
theorem eq_16 (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) {A B E E' : Type}
    (U : Hilbert (A × E) ≃ₗᵢ[ℂ] Hilbert (B × E')) (θ₁ θ₂ : State E) (n : ℕ)
    (S : AdaptiveStrategy A B n) :
    hypTestRelEnt ε (diagState (S.law (envChannel U θ₁.coefficients)))
        (diagState (S.law (envChannel U θ₂.coefficients))) ≤
      hypTestRelEnt ε (tensorPowMat θ₁.coefficients (n + 1))
        (tensorPowMat θ₂.coefficients (n + 1)) := by sorry

end TakeokaWildeNoise
