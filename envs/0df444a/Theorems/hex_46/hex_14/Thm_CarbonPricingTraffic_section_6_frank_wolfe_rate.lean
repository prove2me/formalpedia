-- Prove2me | Theorems.hex_46.hex_14.Thm_CarbonPricingTraffic_section_6_frank_wolfe_rate
-- name    : CarbonPricingTraffic.section_6_frank_wolfe_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:38:19.469894+00:00
-- url     : https://prove2.me/theorems/4614e74a-c9f6-56f6-b7c8-fb36d3962259
-- title:
--   Frank–Wolfe converges at rate $O(1/k)$ on the BMW potential
-- statement:
--   Let $\Phi$ be a convex potential of the path cost $c$ on the set $F$ of feasible flows (Definition 4.1), for example the BMW potential $\Phi_\lambda$ of the priced cost $c^\lambda$. Assume $\Phi$ is **$L$-smooth** on $F$,
--   $$\Phi(z)\ \le\ \Phi(x)+\langle c(x),z-x\rangle+\frac L2\,\|z-x\|^2\qquad(x,z\in F),$$
--   and that $\|z-x\|^2\le D^2$ for all $x,z\in F$ (squared Euclidean norms). The **Frank–Wolfe method** starts from some $x_0\in F$ and, for $k=0,1,2,\dots$:
--
--   1. chooses $y_k\in F$ minimizing the linearization $\langle c(x_k),\cdot\rangle$ over $F$ (an all-or-nothing assignment on shortest paths);
--   2. sets
--   $$x_{k+1}=x_k+\frac{2}{k+2}\,(y_k-x_k).$$
--
--   Then every iterate is feasible, and for every $k\ge1$ and every feasible flow $x^*$,
--   $$\Phi(x_k)-\Phi(x^*)\ \le\ \frac{2LD^2}{k+2}.$$
--
--   Section 6 computes equilibria by minimizing the BMW potential with a Frank–Wolfe type algorithm. This is the classical $O(1/k)$ guarantee for that method. Since Wardrop equilibria are exactly the minimizers of $\Phi_\lambda$ (Proposition 4.1), the bound measures how close the iterates come to the equilibrium potential value.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35 ('determine an approximate minimum of the BMW potential using a simple Frank–Wolfe type algorithm as first proposed in Dafermos [16]'); classical rate: Frank and Wolfe, Naval Res. Logist. Quart. 3 (1956); Jaggi, ICML 2013, Theorem 1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Convergence rate of the Frank–Wolfe method for the BMW potential** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35:
equilibria are computed by minimizing the BMW potential with "a simple Frank–Wolfe type algorithm as
first proposed in Dafermos"; the rate is the classical one of Frank and Wolfe). Let `Φ` be a convex
potential of the cost `c` on `F` (Definition 4.1), `L`-smooth on `F` in the sense
`Φ(z) ≤ Φ(x) + ⟨c(x), z − x⟩ + (L/2) ‖z − x‖²` for `x, z ∈ F`, and let `‖z − x‖² ≤ D²` on `F`
(squared Euclidean norms). Start from `x₀ ∈ F`, let each `y_k ∈ F` minimize the linearization
`⟨c(x_k), ·⟩` over `F` (an all-or-nothing shortest-path flow), and set
`x_{k+1} = x_k + 2/(k+2) · (y_k − x_k)`. Then every iterate is feasible and for every `k ≥ 1` and
every feasible `x*`, `Φ(x_k) − Φ(x*) ≤ 2 L D² / (k + 2)`. -/
theorem section_6_frank_wolfe_rate (N : Inst) (c : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ c) (L D2 : ℝ) (hL : 0 ≤ L)
    (hsmooth : ∀ x ∈ N.feasible, ∀ z ∈ N.feasible,
      Φ z ≤ Φ x + ∑ ip, c x ip * (z ip - x ip) + L / 2 * ∑ ip, (z ip - x ip) ^ 2)
    (hdiam : ∀ x ∈ N.feasible, ∀ z ∈ N.feasible, ∑ ip, (z ip - x ip) ^ 2 ≤ D2)
    (x y : ℕ → N.Flow) (hx0 : x 0 ∈ N.feasible)
    (hy : ∀ k, y k ∈ N.feasible ∧
      ∀ z ∈ N.feasible, ∑ ip, c (x k) ip * y k ip ≤ ∑ ip, c (x k) ip * z ip)
    (hstep : ∀ k : ℕ, x (k + 1) = x k + (2 / ((k : ℝ) + 2)) • (y k - x k)) :
    (∀ k, x k ∈ N.feasible) ∧
    ∀ xs ∈ N.feasible, ∀ k : ℕ, 1 ≤ k → Φ (x k) - Φ xs ≤ 2 * L * D2 / ((k : ℝ) + 2) := by sorry

end CarbonPricingTraffic
