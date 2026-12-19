-- Prove2me | Theorems.hex_13.hex_8d.Thm_CarbonPricingTraffic_claim_5_1_multi_pollutant_minimal_weighted_price
-- name    : CarbonPricingTraffic.claim_5_1_multi_pollutant_minimal_weighted_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:51:36.142906+00:00
-- url     : https://prove2.me/theorems/138d27bf-ac98-595f-a03c-cba627dea914
-- title:
--   Several pollutants: strictly implementing price vectors form a closed set with a cheapest weighted element
-- statement:
--   This result covers several pollutants at once. It shows that the price vectors that strictly implement a budget form a closed set, and that a cheapest such vector exists for every positive weighting of the prices.
--
--   Let $F$ be the set of feasible flows of a routing instance. Let $\tau : F \to \mathbb{R}^P$ be continuous travel times that are strictly monotone on $F$:
--   $$
--   \langle \tau(x) - \tau(y),\, x - y \rangle > 0 \qquad \text{for all distinct } x, y \in F .
--   $$
--   Let $J$ be a finite set of pollutants, and let pollutant $j$ be emitted at the constant rate $g_{j,p}$ on path $p$. For a price vector $\lambda \in \mathbb{R}^J$, travellers on path $p$ face the cost $c^\lambda_p(x) = \tau_p(x) + \sum_j \lambda_j g_{j,p}$. Write $\mathrm{WE}(\lambda)$ for the set of Wardrop equilibria of $c^\lambda$, and $G_j(x) = \sum_p g_{j,p} x_p$ for the total emission of pollutant $j$.
--
--   Fix a budget vector $B \in \mathbb{R}^J$ and let
--   $$
--   S = \bigl\{\lambda \in \mathbb{R}^J_{\ge 0} \;:\; G_j(x) \le B_j \text{ for all } j \in J \text{ and all } x \in \mathrm{WE}(\lambda)\bigr\}
--   $$
--   be the set of price vectors that strictly implement $B$ (Definition 2.2.4). Then:
--
--   1. $S$ is a closed subset of $\mathbb{R}^J$.
--   2. Let $w \in \mathbb{R}^J$ be a weight vector with $w_j > 0$ for all $j$. If $S$ is nonempty, then some $\lambda^* \in S$ satisfies
--   $$
--   \sum_{j} w_j \lambda^*_j \le \sum_j w_j \lambda_j \qquad \text{for all } \lambda \in S .
--   $$
--
--   Lemma 5.6 of the source defines the minimal implementing price for a single pollutant as a minimum, and Claim 5.1 is the closedness argument behind that minimum. This theorem is the analogue for several pollutants and strictly monotone travel times.
--
--   There is no single "smallest" price vector, because $\mathbb{R}^J$ has no total order. A regulator can instead fix weights $w_j$, for example the relative political cost of each price, and ask for the price vector that minimizes the weighted price level while still guaranteeing every budget. The theorem shows that this problem always has a solution once some implementing vector exists.
--
--   **Formalization Note.** The travel times are an arbitrary map on flows, with continuity and strict monotonicity assumed on $F$. The externalities are constant (`Inst.constExt g0`). $S$ is defined using "every equilibrium respects $B$". Under strict monotonicity, $\mathrm{WE}(\lambda)$ is a singleton, so this is the same as "some equilibrium respects $B$".
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: "Pricing multiple pollutants" (Section 1, p. 4); Definition 2.2.4 (strict implementability, p. 9); Lemma 5.6 and Claim 5.1 (p. 34), here for several pollutants and strictly monotone travel times.

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Several pollutants, strictly monotone travel times: the strictly implementing price vectors
form a closed set, and a cheapest one exists for every positive weighting** (Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: pricing multiple
pollutants, Section 1, p. 4; strict implementability, Definition 2.2.4, p. 9; the closedness argument
of Claim 5.1 inside the proof of Lemma 5.6, p. 34, which defines the minimal price for one
pollutant). Let `τ` be continuous and strictly monotone on `F` and let the externalities be
constant, `g_{j,p}`, for a finite set `J` of pollutants. For a budget vector `B ∈ ℝ^J` let `S` be
the set of price vectors `λ ≥ 0` such that every Wardrop equilibrium of `c^λ` respects `B`.
1. `S` is closed in `ℝ^J`.
2. For every weight vector `w` with `w_j > 0`, if `S` is nonempty then some `λ* ∈ S` minimizes
   `∑_j w_j λ_j` over `S`. -/
theorem claim_5_1_multi_pollutant_minimal_weighted_price (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) :
    let S : Set (J → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    IsClosed S ∧
      (S.Nonempty → ∃ l ∈ S, ∀ l' ∈ S, ∑ j, w j * l j ≤ ∑ j, w j * l' j) := by sorry

end CarbonPricingTraffic
