-- Prove2me | Theorems.hex_25.hex_7c.Thm_CarbonPricingTraffic_theorem_4_1_mixing
-- name    : CarbonPricingTraffic.theorem_4_1_mixing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:00:20.987586+00:00
-- url     : https://prove2.me/theorems/257c4fa2-2725-5226-9ec7-56afd18880cb
-- title:
--   Theorem 4.1 (iii), proof: mixing preserves strict feasibility
-- statement:
--   Let $X$ be a real vector space, $F\subseteq X$ convex, and for $j\in J$ let $h_j:X\to\mathbb R$ be convex on $F$; in (P), $h_j=\alpha_j\Psi_j+\beta_j-B_j$. Let $z\in F$ be feasible, i.e. $h_j(z)\le0$ for all $j$. Let $x\in F$ satisfy $h_j(x)\le0$ for all $j$ and $h_j(x)<0$ for all $j$ in a set $N\subseteq J$, for instance the constraints with non-affine $\Psi_j$. Then for every $\theta\in(0,1]$ the mixture
--   $$
--   w=\theta x+(1-\theta)z
--   $$
--   lies in $F$, satisfies $h_j(w)\le0$ for all $j$, and satisfies $h_j(w)<0$ for all $j\in N$.
--
--   In the proof of Theorem 4.1 (iii), this is how the Slater condition is verified. Mixing the given flow, which satisfies the non-affine constraints strictly, with a flow $z$ in the relative interior of the feasible set of (P) yields a flow that has both properties. Rockafellar's Theorem 28.2 then provides a KKT multiplier vector.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.1, Statement (iii), p. 20

import Mathlib

namespace CarbonPricingTraffic

/-- **Mixing step in the proof of Theorem 4.1 (iii)** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 20). Let `x, z ∈ F` with `F` convex,
let every `h_j = α_j Ψ_j + β_j - B_j` be convex on `F`, let `z` be feasible (`h_j(z) ≤ 0` for all `j`)
and let `x` satisfy the constraints in a set `N` strictly (`h_j(x) < 0` for `j ∈ N`) and the others
weakly. Then for every `θ ∈ (0, 1]` the mixture `w = θ x + (1 - θ) z` lies in `F`, satisfies all
constraints, and satisfies the constraints in `N` strictly. -/
theorem theorem_4_1_mixing {X J : Type} [AddCommGroup X] [Module ℝ X] (F : Set X)
    (hF : Convex ℝ F) (h : J → X → ℝ) (hconv : ∀ j, ConvexOn ℝ F (h j)) (N : Set J)
    (x z : X) (hx : x ∈ F) (hz : z ∈ F) (hzfeas : ∀ j, h j z ≤ 0) (hxfeas : ∀ j, h j x ≤ 0)
    (hxstrict : ∀ j ∈ N, h j x < 0) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    θ • x + (1 - θ) • z ∈ F ∧ (∀ j, h j (θ • x + (1 - θ) • z) ≤ 0) ∧
      ∀ j ∈ N, h j (θ • x + (1 - θ) • z) < 0 := by sorry

end CarbonPricingTraffic
