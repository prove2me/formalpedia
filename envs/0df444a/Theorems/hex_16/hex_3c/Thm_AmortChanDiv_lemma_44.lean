-- Prove2me | Theorems.hex_16.hex_3c.Thm_AmortChanDiv_lemma_44
-- name    : AmortChanDiv.lemma_44
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:47.043403+00:00
-- url     : https://prove2.me/theorems/163c541b-0f0a-5536-aade-ae58e99132fa
-- title:
--   Lemma 44 — data-processed triangle inequalities for the c-distance and the Bures distance
-- statement:
--   For a positive trace-preserving linear map $P_{A\to B}$ and states $\rho_A,\sigma_A,\omega_B$: $c(P(\rho),\omega)\le c(\rho,\sigma)+c(P(\sigma),\omega)$ (A16) and $B(P(\rho)\|\omega)\le B(\rho\|\sigma)+B(P(\sigma)\|\omega)$ (A17).
--
--   Differences from the source:
--   - encoding: divergences and exponents with values in ℝ ∪ {±∞} → EReal, with −log₂ 0 = +∞, sup ∅ = −∞, inf ∅ = +∞; reason: Lean convention; same instances
-- source:
--   arXiv:1808.01498v2, Lemma 44, p. 48

import Mathlib
import Definitions.hex_cc.hex_23.Def_AmortChanDiv_ChannelDivergences

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

noncomputable section

open Classical

namespace AmortChanDiv

open RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- **Lemma 44** (Data-processed triangle inequalities, p. 48). For a positive trace-preserving map
`P_{A→B}` and states `ρ_A, σ_A, ω_B`: `c(P(ρ), ω) ≤ c(ρ, σ) + c(P(σ), ω)` (A16) and
`B(P(ρ)‖ω) ≤ B(ρ‖σ) + B(P(σ)‖ω)` (A17). -/
theorem lemma_44 (P : MatrixMap a b ℂ) (hP : P.IsPositive) (hTP : P.IsTracePreserving)
    (ρ σ : Matrix a a ℂ) (ω : Matrix b b ℂ) (hρ : IsDensity ρ) (hσ : IsDensity σ) (hω : IsDensity ω) :
    cDist (P ρ) ω ≤ cDist ρ σ + cDist (P σ) ω ∧
    bures (P ρ) ω ≤ bures ρ σ + bures (P σ) ω := by sorry

end AmortChanDiv
