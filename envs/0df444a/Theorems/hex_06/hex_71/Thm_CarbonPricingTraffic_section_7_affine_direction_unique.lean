-- Prove2me | Theorems.hex_06.hex_71.Thm_CarbonPricingTraffic_section_7_affine_direction_unique
-- name    : CarbonPricingTraffic.section_7_affine_direction_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:01:36.221137+00:00
-- url     : https://prove2.me/theorems/0671f6e4-bbd6-574b-819a-d7c3777cf4da
-- title:
--   Strictly monotone affine costs: the support system determines the equilibrium direction uniquely
-- statement:
--   Section 5 of the source computes the equilibrium curve by fixing an edge state, which turns the equilibrium conditions into linear constraints (polyhedron $P(\mathcal S)$, Lemma 5.3, p. 29). On each resulting price interval the curve is an affine interpolation ((14), p. 30). For general, not necessarily separable, affine travel times $\tau(x) = Ax + b$, the change of the equilibrium on a common support solves a linear **support system**. This result shows that, when $A$ is strictly monotone, that system has at most one solution, so the direction of the equilibrium curve is pinned down by a single linear solve.
--
--   **Setting.**
--
--   - $A$ is a real matrix indexed by paths and is strictly monotone: $\langle z, Az\rangle > 0$ for every nonzero $z$.
--   - $S$ is a set of paths, $g$ is the vector of externality factors, and $\kappa$ is a real number (the price increment).
--
--   A vector $\Delta$ indexed by paths **solves the support system** if:
--
--   1. $\sum_{p \in \mathcal P_i} \Delta_p = 0$ for every commodity $i$;
--   2. $\Delta_p = 0$ for every path $p \notin S$;
--   3. for all paths $p, q \in S$ of the same commodity,
--   $$
--   (A\Delta)_p + \kappa\, g_p = (A\Delta)_q + \kappa\, g_q .
--   $$
--
--   **Claim.** The support system has at most one solution.
--
--   Together with the [linear system satisfied by two equilibria with a common support](p2m:theorem/f077d356-4ea7-5f83-9ead-66fee2ef736b), this shows the following for strictly monotone affine costs. Once the support $S$ is known, the change of the equilibrium between two prices with that support is the unique solution of a linear system. Following the equilibrium curve beyond the separable setting therefore needs one linear solve per support piece.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, active supports (12)-(13), polyhedron P(S) and Lemma 5.3 (p. 29); Lemma 5.4 and (14) (p. 30); Section 7 (p. 40), extension of the algorithms beyond separable piecewise-affine travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Affine travel times: the support system determines the equilibrium direction uniquely**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, active supports (12)–(13), the polyhedron `P(S)` and Lemma 5.3, p. 29;
Lemma 5.4 and (14), p. 30; Section 7, p. 40, extending the algorithms beyond separable
piecewise-affine travel times). Let `A` be a matrix indexed by paths that is strictly monotone,
`⟨z, A z⟩ > 0` for every nonzero `z`, let `S` be a set of paths, `g` the externality factors and
`κ` a real number (the price increment). Call `Δ` a solution of the support system if
1. `∑_{p ∈ P_i} Δ_p = 0` for every commodity `i`;
2. `Δ_p = 0` for every path `p ∉ S`;
3. `(A Δ)_p + κ g_p = (A Δ)_q + κ g_q` for all paths `p, q ∈ S` of the same commodity.
Then the support system has at most one solution. -/
theorem section_7_affine_direction_unique (N : Inst) (A : N.Path → N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q)
    (S : Set N.Path) (g0 : N.Path → ℝ) (κ : ℝ) (Δ Δ' : N.Flow) :
    let sys : N.Flow → Prop := fun D =>
      (∀ i : N.I, ∑ p : N.P i, D ⟨i, p⟩ = 0) ∧ (∀ ip : N.Path, ip ∉ S → D ip = 0) ∧
      (∀ (i : N.I) (p q : N.P i), (⟨i, p⟩ : N.Path) ∈ S → (⟨i, q⟩ : N.Path) ∈ S →
        ∑ r, A ⟨i, p⟩ r * D r + κ * g0 ⟨i, p⟩ = ∑ r, A ⟨i, q⟩ r * D r + κ * g0 ⟨i, q⟩)
    sys Δ → sys Δ' → Δ = Δ' := by sorry

end CarbonPricingTraffic
