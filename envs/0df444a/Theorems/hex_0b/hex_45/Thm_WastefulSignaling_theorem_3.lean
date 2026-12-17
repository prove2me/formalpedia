-- Prove2me | Theorems.hex_0b.hex_45.Thm_WastefulSignaling_theorem_3
-- name    : WastefulSignaling.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:33.394482+00:00
-- url     : https://prove2.me/theorems/0b453e56-4e6d-5ee8-a15c-ca1f74154191
-- title:
--   Comparative statics: higher β̃ and lower σ̃ raise waste
-- statement:
--   Let $(s_i,B_i,D_i,S_i)$, $i=1,2$, be multiplicative environments satisfying Assumption 1 on the same $[0,\bar\theta\rangle$, with separating equilibria $A_i$. For every $\theta'\in(0,\bar\theta\rangle$: if $\tilde\beta_2(\theta)\ge\tilde\beta_1(\theta)$ and $\tilde\sigma_2(\theta)\le\tilde\sigma_1(\theta)$ for all $\theta\in(0,\theta')$, then $W_2(\theta')\ge W_1(\theta')$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Theorem 3, p. 10 (PDF p. 11)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative

open Set
open scoped ENNReal

namespace WastefulSignaling

/-- **Theorem 3** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Theorem 3, p. 10 (PDF p. 11)). Assume multiplicative costs. Consider two environments with
benefit and strain elasticities `(β̃₁, σ̃₁)` and `(β̃₂, σ̃₂)` respectively, and corresponding waste
ratios `W₁` and `W₂`. For any `θ' > 0`, if `β̃₂(θ) ≥ β̃₁(θ)` and `σ̃₂(θ) ≤ σ̃₁(θ)` for all
`θ ∈ (0, θ')`, then `W₂(θ') ≥ W₁(θ')`.

**Formalization Note.** The two multiplicative environments `(sᵢ, Bᵢ, Dᵢ, Sᵢ)` share the type
space `[0, θ̄⟩`, may differ in everything else, and each satisfies Assumption 1; `Aᵢ` is any
separating equilibrium of environment `i`. `θ' ∈ (0, θ̄⟩`. -/
theorem theorem_3 (θbar : ℝ≥0∞) (s₁ s₂ : ℝ) (B₁ B₂ D₁ D₂ : ℝ → ℝ) (S₁ S₂ : ℝ → ℝ≥0∞)
    (h₁ : IsMultiplicativeEnv θbar s₁ B₁ D₁ S₁) (h₂ : IsMultiplicativeEnv θbar s₂ B₂ D₂ S₂)
    (A₁ A₂ : ℝ → ℝ)
    (hA₁ : IsSeparatingEqPure θbar (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁)
    (hA₂ : IsSeparatingEqPure θbar (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂)
    (θ' : ℝ) (hθ' : θ' ∈ posTypes θbar)
    (hβ : ∀ θ ∈ Ioo 0 θ', benefitElasticity B₁ θ ≤ benefitElasticity B₂ θ)
    (hσ : ∀ θ ∈ Ioo 0 θ', strainElasticity S₂ θ ≤ strainElasticity S₁ θ) :
    waste (fun t => s₁ * B₁ t) (mulCost D₁ S₁) A₁ θ' ≤
      waste (fun t => s₂ * B₂ t) (mulCost D₂ S₂) A₂ θ' := by sorry

end WastefulSignaling
