-- Prove2me | Theorems.hex_07.hex_ac.Thm_CarbonPricingTraffic_section_7_elastic_monotone
-- name    : CarbonPricingTraffic.section_7_elastic_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:48:51.822598+00:00
-- url     : https://prove2.me/theorems/07ac65a4-3dfe-5542-80b1-1edb9b048c9e
-- title:
--   Elastic demand preserves (strict) monotonicity of travel times
-- statement:
--   Let $N$ be a routing instance and let the road travel times $\tau$ be continuous and **monotone** on nonnegative road flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad(x,y\ge0).$$
--   Give each commodity $i$ an outside option $\bot$ (public transport, or forgoing the trip) with prescribed cost $o_i$ and externality $0$. This yields the **elastic instance** $N'$, in which commodity $i$ splits its demand $d_i$ between its road paths and $\bot$. A road path $p$ costs $\tau_{i,p}(x^{\mathrm{road}})$ and carries constant externalities $g^0_{i,p,j}$. Then:
--
--   1. the elastic travel times $\tau'$ are monotone on the feasible set $F'$ of $N'$;
--   2. for every price vector $\lambda$ the set of elastic Wardrop equilibria $\mathrm{WE}'(\lambda)$ is nonempty, convex and compact;
--   3. if $\tau$ is **strictly** monotone on nonnegative road flows, then $\tau'$ is strictly monotone on $F'$, and for every price vector the elastic Wardrop equilibrium is unique.
--
--   The conclusion of the paper notes that with outside options the game keeps the form studied there, so its implementability and pricing results continue to apply. This statement checks that the monotone-cost theory also transfers. The outside option contributes nothing to $\langle\tau'(x)-\tau'(y),x-y\rangle$, and the outside flow is determined by the road flow through the demand constraint. Consequently all results proved for monotone travel times (Lemma 4.1, the binary search, the market-price interval, Theorem 4.2) hold in the elastic-demand model.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (elastic road demand via an outside option; 'the game retains the form studied in this paper'); Section 1.2, p. 8 (Smith's variational inequality and uniqueness of equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Elastic demand preserves monotonicity** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: with an outside
option per commodity "the game retains the form studied in this paper"; combined with the
monotone-cost theory of Smith cited in Section 1.2, p. 8). Let the road travel times `τ` be
continuous and monotone on nonnegative road flows, let `o_i` be the outside option costs, and form
the elastic instance `N'` (paths `some p` on the road, `none` for the outside option) as in the
elastic-demand construction, with constant road externalities `g0` lifted by `0` on the outside
option. Then:
1. the elastic travel times `τ'` are monotone on the feasible set `F'` of `N'`;
2. for every price vector `λ` the set of elastic Wardrop equilibria `WE'(λ)` is nonempty, convex
   and compact;
3. if `τ` is strictly monotone on nonnegative road flows, then `τ'` is strictly monotone on `F'`
   and the elastic Wardrop equilibrium is unique for every price vector. -/
theorem section_7_elastic_monotone (N : Inst) {J : Type} [Fintype J] (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ {x | ∀ ip, 0 ≤ x ip})
    (hmon : ∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) →
      0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (o : N.I → ℝ) (g0 : J → N.Path → ℝ) :
    let N' : Inst := { I := N.I, P := fun i => Option (N.P i), d := N.d, d_pos := N.d_pos }
    let road : N'.Flow → N.Flow := fun x ip => x ⟨ip.1, some ip.2⟩
    let τ' : N'.Flow → N'.Flow := fun x ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) (o ip.1) (fun p => τ (road x) ⟨ip.1, p⟩)
    let g' : J → N'.Path → ℝ := fun j ip =>
      Option.elim (ip.2 : Option (N.P ip.1)) 0 (fun p => g0 j ⟨ip.1, p⟩)
    (∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, 0 ≤ ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip)) ∧
    (∀ l : J → ℝ, (N'.WE τ' (Inst.constExt g') l).Nonempty ∧
      Convex ℝ (N'.WE τ' (Inst.constExt g') l) ∧ IsCompact (N'.WE τ' (Inst.constExt g') l)) ∧
    ((∀ x y : N.Flow, (∀ ip, 0 ≤ x ip) → (∀ ip, 0 ≤ y ip) → x ≠ y →
        0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) →
      (∀ x ∈ N'.feasible, ∀ y ∈ N'.feasible, x ≠ y →
        0 < ∑ ip, (τ' x ip - τ' y ip) * (x ip - y ip)) ∧
      ∀ l : J → ℝ, ∃! x, x ∈ N'.WE τ' (Inst.constExt g') l) := by sorry

end CarbonPricingTraffic
