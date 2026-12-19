-- Prove2me | Theorems.hex_10.hex_f7.Thm_CarbonPricingTraffic_section_7_affine_minimal_price_interior_piece
-- name    : CarbonPricingTraffic.section_7_affine_minimal_price_interior_piece
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:29:43.014965+00:00
-- url     : https://prove2.me/theorems/10f7bca8-9a28-5817-a214-ad632514f7fa
-- title:
--   Non-separable affine travel times: the minimal price of a feasible budget is $0$ or an explicit root between two consecutive breakpoints
-- statement:
--   For strictly monotone affine travel times, including non-separable and non-symmetric ones, the minimal carbon price implementing a feasible emission budget is found by linear interpolation on one of finitely many bounded pieces of the equilibrium curve. This is the terminal step of the binary search of Theorem 5.2, carried over to the non-separable affine setting, with the unbounded last piece ruled out.
--
--   Let $P$ be the set of commodity–path pairs, and let the travel times be
--   $$\tau_p(x)=\sum_{q\in P}A_{p,q}\,x_q+b_p .$$
--   Here $A$ is strictly monotone: $\langle z,Az\rangle>0$ for every nonzero $z$. Let $g$ be constant externality factors, $G(x)=\sum_p g_p x_p$, and let $x(\lambda)$ be the unique Wardrop equilibrium at price $\lambda$. There are breakpoints $0=t_0<\dots<t_n$ with $n\le2^{|P|}$ such that $x$ is affine on each $[t_{k-1},t_k]$ and constant on $[t_n,\infty)$.
--
--   Let $B$ be a feasible budget, i.e. $G(y)\le B$ for some feasible flow $y$. Then the minimal implementing price
--   $$\lambda^*=\min\{\lambda\ge0:\ G(x(\lambda))\le B\}$$
--   exists and satisfies $\lambda^*\le t_n$. Moreover, either $\lambda^*=0$, or there is $k\in\{1,\dots,n\}$ with
--   $$t_{k-1}<\lambda^*\le t_k,\qquad G(x(t_{k-1}))>B\ge G(x(t_k)),$$
--   and
--   $$\lambda^*=t_{k-1}+\frac{\bigl(G(x(t_{k-1}))-B\bigr)\,(t_k-t_{k-1})}{G(x(t_{k-1}))-G(x(t_k))}.$$
--
--   So the minimal price is determined by the emissions at two consecutive breakpoints. Locating it requires only comparing $G(x(t_k))$ with $B$ along at most $2^{|P|}$ breakpoints, for instance by bisection on $k$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, https://arxiv.org/abs/2508.09280: Theorem 5.2 and its proof (pp. 32-33); Corollary 3.1 (p. 13); Section 7 (p. 40).

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine

namespace CarbonPricingTraffic

/-- **Strictly monotone affine (non-separable) travel times: the minimal implementing price of a
feasible budget is `0` or an explicit root inside one of at most `2^|P|` bounded pieces** (Griesbach,
Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.2
and its proof, pp. 32–33: "If G(x(λ̲)) > B and G(x(λ̄)) ≤ B, there is a unique λ ∈ (λ̲, λ̄] such that
G(x(λ)) = B and this value can be computed explicitly and yields the solution to the problem", there
for separable piecewise-affine travel times; Corollary 3.1, p. 13; Section 7, p. 40, extending the
algorithms beyond separable piecewise-affine travel times). Let `τ_p(x) = ∑_q A_{p,q} x_q + b_p` with
a strictly monotone matrix `A` (`⟨z, A z⟩ > 0` for every nonzero `z`; `A` need not be symmetric),
constant externality factors `g`, and `G(x) = ∑_p g_p x_p`. Then the unique-equilibrium curve `x(λ)`
has breakpoints `0 = t_0 < … < t_n`, `n ≤ 2^|P|`, is affine on each `[t_{k-1}, t_k]` and constant on
`[t_n, ∞)`, and for every feasible budget `B` (`G(y) ≤ B` for some feasible flow `y`) the minimal
price `λ* = min {λ ≥ 0 | G(x(λ)) ≤ B}` exists, satisfies `λ* ≤ t_n`, and either `λ* = 0` or, for
some `k`, `t_{k-1} < λ* ≤ t_k`, `G(x(t_{k-1})) > B ≥ G(x(t_k))` and
`λ* = t_{k-1} + (G(x(t_{k-1})) − B)(t_k − t_{k-1}) / (G(x(t_{k-1})) − G(x(t_k)))`. -/
theorem section_7_affine_minimal_price_interior_piece (N : Inst) (A : N.Path → N.Path → ℝ) (b : N.Path → ℝ) (g0 : N.Path → ℝ)
    (hA : ∀ z : N.Flow, z ≠ 0 → 0 < ∑ p, z p * ∑ q, A p q * z q) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    ∃ xf : ℝ → N.Flow, (∀ (l : ℝ) (y : N.Flow), y ∈ N.WE1 τ g0 l ↔ y = xf l) ∧
      ∃ n : ℕ, n ≤ 2 ^ Fintype.card N.Path ∧ ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ StrictMono t ∧
        (∀ k : Fin n, AffineOnSet xf (Set.Icc (t k.castSucc) (t k.succ))) ∧
        (∀ l, t (Fin.last n) ≤ l → xf l = xf (t (Fin.last n))) ∧
        ∀ B : ℝ, (∃ y ∈ N.feasible, N.G1 g0 y ≤ B) →
          ∃ ls : ℝ, IsLeast {l | 0 ≤ l ∧ N.G1 g0 (xf l) ≤ B} ls ∧ ls ≤ t (Fin.last n) ∧
            (ls = 0 ∨
              ∃ k : Fin n, t k.castSucc < ls ∧ ls ≤ t k.succ ∧
                B < N.G1 g0 (xf (t k.castSucc)) ∧ N.G1 g0 (xf (t k.succ)) ≤ B ∧
                ls = t k.castSucc + (N.G1 g0 (xf (t k.castSucc)) - B) * (t k.succ - t k.castSucc) /
                  (N.G1 g0 (xf (t k.castSucc)) - N.G1 g0 (xf (t k.succ)))) := by sorry

end CarbonPricingTraffic
