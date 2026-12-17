-- Prove2me | Theorems.hex_35.hex_60.Thm_WastefulSignaling_proposition_4
-- name    : WastefulSignaling.proposition_4
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:44.814604+00:00
-- url     : https://prove2.me/theorems/3560c9eb-f8c4-5b3f-a615-ecf2f5e7ca68
-- title:
--   Monotone elasticity ratio gives monotone waste
-- statement:
--   For every separating equilibrium of a multiplicative environment satisfying Assumption 1: if $\tilde\rho=\tilde\beta/\tilde\sigma$ is nondecreasing on $(0,\bar\theta)$ then $W$ is nondecreasing on $(0,\bar\theta\rangle$; if $\tilde\rho$ is nonincreasing then $W$ is nonincreasing.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 4, p. 20 (PDF p. 21)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 4** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 4, p. 20 (PDF p. 21)). Assume multiplicative costs. If `ρ̃(θ) = β̃(θ)/σ̃(θ)` is
nondecreasing, then `W(θ)` is nondecreasing; if `ρ̃(θ)` is nonincreasing, then `W(θ)` is
nonincreasing.

**Formalization Note.** `ρ̃` is defined on the interior `(0, θ̄)` (where the elasticities are);
`W` on `(0, θ̄⟩`. For every separating equilibrium of every multiplicative environment
satisfying Assumption 1. -/
theorem proposition_4 (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (A : ℝ → ℝ)
    (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A) :
    (MonotoneOn (fun θ => benefitElasticity B θ / strainElasticity S θ) (interiorTypes θbar) →
      MonotoneOn (waste (fun t => s * B t) (mulCost D S) A) (posTypes θbar)) ∧
    (AntitoneOn (fun θ => benefitElasticity B θ / strainElasticity S θ) (interiorTypes θbar) →
      AntitoneOn (waste (fun t => s * B t) (mulCost D S) A) (posTypes θbar)) := by sorry

end WastefulSignaling
