-- Prove2me | Theorems.hex_1f.hex_99.Thm_CarbonPricingTraffic_theorem_4_2_monotone
-- name    : CarbonPricingTraffic.theorem_4_2_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:22:26.933648+00:00
-- url     : https://prove2.me/theorems/1f99fcd3-7222-5042-8911-d0d91614f6e9
-- title:
--   Theorem 4.2 for monotone travel times (no potentials)
-- statement:
--   Let the travel times $\tau$ be continuous and **monotone** on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad(x,y\in F),$$
--   possibly asymmetric and without a potential. Let each externality function $g_j$ be continuous on $F$ and $(\alpha_j,\beta_j)$-smooth. Let $y$ be a feasible flow that strictly respects a budget $B\ge0$, and put
--   $$U=\sum_{j}\frac{G_j(y)}{B_j},\qquad \rho>U,\qquad D=\max_{x\in F}\langle\tau(y),y-x\rangle .$$
--   Then the prices
--   $$\lambda_j=\frac{D+1}{(\rho-U)\,\alpha_j\,B_j}$$
--   are nonnegative, $\mathrm{WE}(\lambda)\neq\emptyset$, every $x\in\mathrm{WE}(\lambda)$ respects the relaxed budget $B'_j=\rho\,\frac{\alpha_j}{1-\beta_j}\,B_j$, and in particular $B'$ is strictly implementable.
--
--   Theorem 4.2 assumes that $\tau$ (and $g$) have convex potentials. Its proof, however, uses the potential of $\tau$ only to conclude that $\tau$ is monotone. This statement records that monotonicity, together with continuity for the existence of an equilibrium, is all that is needed, so the explicit prices also work for asymmetric travel times.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24 ('Convexity of Φ implies monotonicity of τ, and thus ⟨τ(x), y − x⟩ ≤ ⟨τ(y), y − x⟩ ≤ D'), generalized from convex potentials to monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **Theorem 4.2 for monotone travel times** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 4.2 and its proof, p. 24; the proof uses
the potential of `τ` only through "Convexity of `Φ` implies monotonicity of `τ`"). Let `τ` be
continuous and monotone on `F` (`⟨τ(x) − τ(y), x − y⟩ ≥ 0`), possibly without a potential, let every
`g_j` be continuous on `F` and `(α_j, β_j)`-smooth, let `y` be a feasible flow strictly respecting
`B ≥ 0`, `U = ∑_j G_j(y)/B_j` and `ρ > U`. With `D = max_{x ∈ F} ⟨τ(y), y − x⟩` (written `sSup` of
the image of `F`), the prices `λ_j = (D + 1)/((ρ − U) α_j B_j)` are nonnegative, `WE(λ)` is
nonempty, every `x ∈ WE(λ)` respects `B' = (ρ α_j/(1 − β_j) B_j)_j`, and `B'` is strictly
implementable. -/
theorem theorem_4_2_monotone (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (hτ : ContinuousOn τ N.feasible)
    (g : J → N.Flow → N.Flow) (hg : ∀ j, ContinuousOn (g j) N.feasible)
    (α β : J → ℝ) (hsmooth : ∀ j, IsSmooth N (g j) (α j) (β j))
    (B : J → ℝ) (hB : ∀ j, 0 ≤ B j) (y : N.Flow) (hy : y ∈ N.feasible)
    (hyB : N.StrictlyRespects g B y) (ρ : ℝ)
    (hρ : ∑ j, Inst.totalExt g j y / B j < ρ) :
    (∀ j, 0 ≤ (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)) ∧
    (N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j))).Nonempty ∧
    (∀ x ∈ N.WE τ g (fun j => (sSup ((fun x => ∑ ip, τ y ip * (y ip - x ip)) '' N.feasible) + 1) /
        ((ρ - ∑ k, Inst.totalExt g k y / B k) * α j * B j)),
      N.Respects g (fun j => ρ * (α j / (1 - β j)) * B j) x) ∧
    N.StrictlyImplementable τ g (fun j => ρ * (α j / (1 - β j)) * B j) := by sorry

end CarbonPricingTraffic
