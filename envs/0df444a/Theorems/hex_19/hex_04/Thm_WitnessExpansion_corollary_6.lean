-- Prove2me | Theorems.hex_19.hex_04.Thm_WitnessExpansion_corollary_6
-- name    : WitnessExpansion.corollary_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:50.197477+00:00
-- url     : https://prove2.me/theorems/190469bb-a6f6-5cc1-bf92-fbd394846f80
-- title:
--   Corollary 6 — eventual detection of every state in $D_\infty$
-- statement:
--   For a probabilistic witness ensemble, if $\rho\in D_{\tilde W_\Omega,\mu,\infty}$ then there is $\alpha_0(\rho)<\infty$ with $\rho\in D_{\tilde W_\Omega,\mu,\alpha}$ for every real $\alpha\ge\alpha_0(\rho)$ (A22).
--
--   Differences from the source:
--   - encoding: probabilistic witness ensemble: measurable family of witnesses on a probability space (Ω, μ) → WitnessEnsemble D F (entrywise measurable W, Hermitian, Tr(W_mσ) ≥ 0 on F, detects some state outside F); α ∈ [1,∞] split into real α ≥ 1 and α = ∞ (essSup); reason: same objects; entrywise measurability is measurability of m ↦ W_m
--   - encoding: free set F ⊆ D(H), convex (standing assumption, p. 3) → hypotheses F ⊆ States D, F.Nonempty, Convex ℝ F; reason: a resource theory's free set is a nonempty convex set of states; nonemptiness only excludes the degenerate empty theory, where every sup is vacuous
-- source:
--   arXiv:2606.27105v1, Corollary 6, p. 22

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Corollary 6** (eventual detection of every state in `D_∞`), arXiv:2606.27105v1, p. 22. If
`ρ ∈ D_∞`, there is `α₀(ρ) < ∞` with `ρ ∈ D_α` for all `α ≥ α₀(ρ)` (A22). -/
theorem corollary_6 {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (E : WitnessEnsemble D F)
    (ρ : Matrix D D ℂ) (hρ : ρ ∈ E.detectedInf) :
    ∃ α₀ : ℝ, ∀ α : ℝ, α₀ ≤ α → ρ ∈ E.detected α := by sorry

end WitnessExpansion
