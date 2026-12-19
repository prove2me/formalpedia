-- Prove2me | Theorems.hex_33.hex_ee.Thm_CarbonPricingTraffic_section_1_2_dafermos_affine
-- name    : CarbonPricingTraffic.section_1_2_dafermos_affine
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:30.249019+00:00
-- url     : https://prove2.me/theorems/33ee559b-58f7-5fd0-952d-3fed57846f4d
-- title:
--   Dafermos: affine costs with symmetric PSD Jacobian have convex potential
-- statement:
--   This is Dafermos' characterization of Wardrop equilibria for **nonseparable** travel times with a symmetric positive semidefinite Jacobian, in the case of affine costs. The paper recalls it in Section 1.2.
--
--   Let $\mathcal P$ be the set of commodity–path pairs, $A=(A_{pq})_{p,q\in\mathcal P}$ a real matrix and $b\in\mathbb R^{\mathcal P}$. Consider the affine path costs
--   $$c(x)=Ax+b,\qquad c_p(x)=\sum_{q}A_{pq}x_q+b_p .$$
--   Their Jacobian is $A$. Assume that $A$ is
--
--   1. **symmetric:** $A_{pq}=A_{qp}$ for all $p,q$;
--   2. **positive semidefinite:** $\sum_{p,q}v_pA_{pq}v_q\ge0$ for every $v\in\mathbb R^{\mathcal P}$.
--
--   Define the quadratic
--   $$\Phi(x)=\tfrac12\sum_{p,q}x_pA_{pq}x_q+\sum_p b_px_p .$$
--   Then:
--
--   1. $\Phi$ is convex on $\mathbb R^{\mathcal P}$;
--   2. for all $x,y$,
--   $$\Phi(y)=\Phi(x)+\langle c(x),\,y-x\rangle+\tfrac12\,\langle y-x,\;A(y-x)\rangle ,$$
--   so $c=\nabla\Phi$, i.e. $\Phi$ is a potential of $c$;
--   3. a feasible flow $x\in F$ is a Wardrop equilibrium for $c$ if and only if it minimizes $\Phi$ over $F$:
--   $$x\in\mathrm{WE}\iff \Phi(x)\le\Phi(y)\ \text{ for all } y\in F .$$
--
--   Equilibrium computation thus becomes a convex quadratic program, even though path costs may depend on the flow of other paths. This is the setting of the convex-potential results of Section 4 (Definition 4.1, Proposition 4.1). Without symmetry, no potential exists and only Smith's variational inequality remains.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Dafermos [17]: equilibria with symmetric positive semidefinite Jacobian solve a convex optimization problem); S. Dafermos, Traffic equilibrium and variational inequalities, Transportation Science 14 (1980)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Dafermos: affine travel times with a symmetric positive semidefinite Jacobian**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
Section 1.2, p. 8: "Dafermos [17] showed that Wardrop equilibria with nonseparable edge travel times
are the solution to a convex optimization problem when the Jacobian matrix of the travel time
function is symmetric and positive semidefinite"; affine case). Let the path costs be
`c(x) = A x + b` with `A` symmetric and positive semidefinite (`∑_{p,q} v_p A_{pq} v_q ≥ 0` for all
`v`). Then the quadratic `Φ(x) = ½ ∑_{p,q} x_p A_{pq} x_q + ∑_p b_p x_p` is convex, it satisfies the
exact expansion `Φ(y) = Φ(x) + ⟨c(x), y − x⟩ + ½ ⟨y − x, A (y − x)⟩`, and a feasible flow is a Wardrop
equilibrium for `c` if and only if it minimizes `Φ` over the feasible flows. -/
theorem section_1_2_dafermos_affine (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ)
    (hsym : ∀ p q, A p q = A q p) (hpsd : ∀ v : N.Flow, 0 ≤ ∑ p, ∑ q, v p * A p q * v q) :
    let c : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let Φ : N.Flow → ℝ := fun x => (1 / 2) * ∑ p, ∑ q, x p * A p q * x q + ∑ p, b p * x p
    ConvexOn ℝ Set.univ Φ ∧
    (∀ x y : N.Flow, Φ y = Φ x + ∑ p, c x p * (y p - x p) +
      (1 / 2) * ∑ p, ∑ q, (y p - x p) * A p q * (y q - x q)) ∧
    (∀ x ∈ N.feasible, N.IsWardrop c x ↔ ∀ y ∈ N.feasible, Φ x ≤ Φ y) := by sorry

end CarbonPricingTraffic
