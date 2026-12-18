-- Prove2me | Theorems.hex_17.hex_2f.Thm_CarbonPricingTraffic_lemma_4_1_potential_price_ray
-- name    : CarbonPricingTraffic.lemma_4_1_potential_price_ray
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:38.416041+00:00
-- url     : https://prove2.me/theorems/172f8143-7a96-542d-90f4-ea6e6ee0b5dc
-- title:
--   Prices whose equilibria meet a potential bound form a closed ray $[\lambda^*,\infty)$
-- statement:
--   Consider a traffic network with a single externality class. Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ (not necessarily constant) have a convex potential $\Psi$ on the set $F$ of feasible flows. For a bound $B\in\mathbb R$ let
--   $$
--   \Lambda_B=\{\lambda\ge0:\ \exists\,x\in\mathrm{WE}(\lambda)\ \text{with}\ \Psi(x)\le B\}.
--   $$
--   Then:
--
--   1. $\Lambda_B$ is closed;
--   2. if $\lambda\in\Lambda_B$ and $\mu>\lambda$, then $\mathrm{WE}(\mu)\neq\emptyset$ and **every** $x\in\mathrm{WE}(\mu)$ satisfies $\Psi(x)\le B$;
--   3. if $\min_F\Psi<B$, then $\Lambda_B=[\lambda^*,\infty)$ for some minimal price $\lambda^*\ge0$.
--
--   For constant externalities ($\Psi=G$), the paragraph after Lemma 4.1 uses monotonicity to justify a binary search for the minimal price meeting a budget, and Section 5.2 computes it. This statement provides that structure for every externality with a convex potential: the admissible prices form a closed ray, so the minimal price exists and binary search is valid. Item 2 is stated for $\mu>\lambda$ because at a single price different equilibria may have different values of $\Psi$ (Example 4.2).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and the binary-search paragraph after Remark 4.1 (p. 25), Example 4.2 (p. 25), Section 5.2 (p. 32); generalization to externalities with a convex potential

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The prices meeting a potential budget form a closed ray** (generalization, to externalities with
a convex potential, of the binary-search discussion after Lemma 4.1 of Griesbach, Harks, Klimm, Markl
and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25, and of the existence of a
minimal implementing price used in Section 5.2, p. 32). Assume `|J| = 1`, `τ` has a convex potential
`Φ` and the externality function `g` has a convex potential `Ψ`. For a bound `B` let
`Λ_B = {λ ≥ 0 : ∃ x ∈ WE(λ), Ψ(x) ≤ B}`. Then:
1. `Λ_B` is closed;
2. if `λ ∈ Λ_B` and `λ < μ`, then `WE(μ)` is nonempty and every `x ∈ WE(μ)` has `Ψ(x) ≤ B`;
3. if `min_F Ψ < B`, then `Λ_B = [λ*, ∞)` for a minimal price `λ* ≥ 0`. -/
theorem lemma_4_1_potential_price_ray (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (B : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} ∧
      (∀ t μ, t ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} →
        t < μ → (N.WE τ (fun (_ : Unit) => g) (fun _ => μ)).Nonempty ∧
          ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => μ), Ψ x ≤ B) ∧
      ((∃ y ∈ N.feasible, Ψ y < B) → ∃ t₀ : ℝ, 0 ≤ t₀ ∧
        {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} = Set.Ici t₀) := by sorry

end CarbonPricingTraffic
