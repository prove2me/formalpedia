-- Prove2me | Theorems.hex_22.hex_e9.Thm_WitnessExpansion_observation_1
-- name    : WitnessExpansion.observation_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:49:57.899613+00:00
-- url     : https://prove2.me/theorems/22e99291-5e9b-5f0c-9120-53b9f669ca09
-- title:
--   Observation 1 — threshold from any pure free state
-- statement:
--   Let $O$ be positive semidefinite, $G$ a compact subgroup of $U(D)$, and suppose the pure free states form a single $G$-orbit $F_{\rm pure}=\{U\psi_0U^\dagger\mid U\in G\}$ and $F=\mathrm{Conv}(F_{\rm pure})$ (11). Then for every real $\alpha\ge1$ and for $\alpha=\infty$, and every $\psi\in F_{\rm pure}$, $C_{O,G,\alpha}=\|\psi\|_{O,G,\alpha}$ (12).
--
--   Differences from the source:
--   - generalization: standard seed witness W̃ → any positive semidefinite seed O; reason: standard witnesses are positive semidefinite; Section II D uses the result for positive semidefinite seeds
--   - encoding: G a compact subgroup of U(D) → G : Subgroup (unitaryGroup D ℂ) with IsClosed G; reason: closed subgroups of the compact group U(D) are exactly its compact subgroups
--   - encoding: normalized Haar measure μ_G of the compact group G → haarProb G: Mathlib's Haar measure of the closure Ḡ normalized to mass 1, pushed forward to U(D); reason: every group of the paper is closed, so Ḡ = G; for a finite group it is the uniform average
--   - encoding: real-order WE norm (∫_G Tr(U†W̃Uρ)^α dμ_G)^{1/α} (Eq. (8)) → weMomentR / weNormR with Real.rpow; base Re Tr(U†W̃Uρ) ≥ 0 for positive semidefinite seeds and states; reason: same quantity; Real.rpow is only applied to nonnegative bases
--   - encoding: 1 ≤ α ≤ ∞ → real α ≥ 1 (weNormR, weThresholdR) and α = ∞ (weNormInf, weThresholdInf); reason: covers the same range
-- source:
--   arXiv:2606.27105v1, Observation 1, p. 4

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Observation 1** (threshold from any pure free state), arXiv:2606.27105v1, p. 4. Let the free
set be the convex hull of the pure free states, `F = Conv(F_pure)` (11), and let the pure free
states form a single orbit under `G`: `F_pure = {Uψ₀U† | U ∈ G}`. Then for `1 ≤ α ≤ ∞` and every
`ψ ∈ F_pure`, `C_{W̃,G,α} = ‖ψ‖_{W̃,G,α}` (12). The seed is any positive semidefinite operator
(standard witnesses are positive semidefinite, Section II D). -/
theorem observation_1 {D : Type} [Fintype D] [DecidableEq D] (O : Matrix D D ℂ)
    (hO : O.PosSemidef) (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (ψ₀ : D → ℂ) (hψ₀ : IsUnitVec ψ₀) :
    let Fpure : Set (Matrix D D ℂ) :=
      {ρ | ∃ U ∈ G, ρ = (U : Matrix D D ℂ) * proj ψ₀ * star (U : Matrix D D ℂ)}
    (∀ α : ℝ, 1 ≤ α → ∀ ψ ∈ Fpure, weThresholdR O G α (convexHull ℝ Fpure) = weNormR O G α ψ) ∧
    (∀ ψ ∈ Fpure, weThresholdInf O G (convexHull ℝ Fpure) = weNormInf O G ψ) := by sorry

end WitnessExpansion
