-- Prove2me | Theorems.hex_3b.hex_2b.Thm_ChoresWMMS_exists_alpha_star_eps_wmms
-- name    : ChoresWMMS.exists_alpha_star_eps_wmms
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:21:13.500026+00:00
-- url     : https://prove2.me/theorems/3b2b26e9-9c96-5f39-8a23-19bf7904a365
-- title:
--   Every instance admits an $(\alpha^\star+\varepsilon)$-WMMS allocation
-- statement:
--   Every instance admits an $(\alpha^\star+\varepsilon)$-WMMS allocation.
--
--   For $1<\rho<r$ let
--   $$
--   \alpha(\rho,r)=\rho+\frac{1+\ln(r/\rho)}{\dfrac{1+\ln\rho}{\rho}-\dfrac1r},\qquad \alpha^\star=\inf_{1<\rho<r}\alpha(\rho,r)\;(\approx 4.1242).
--   $$
--   Let $I=(N,M,w,v)$ be any valid instance of weighted chore allocation: a finite nonempty set of agents with positive weights $w_i$, a finite set of chores, and nonnegative additive costs $v_i$. Then for every $\varepsilon>0$ there is an allocation $A$ with
--   $$
--   v_i(A_i)\le(\alpha^\star+\varepsilon)\,\mathrm{WMMS}_i\qquad\text{for every agent } i .
--   $$
--
--   This is the existential content of the "in particular" clause of Theorem 4.2 (universal upper bound) of the source. The source's $\alpha^\star$ is a minimum, which it claims is attained; this statement uses the infimum and does not depend on attainment.
--
--   **Formalization Note** $\alpha^\star$ is written as the `sInf` of the image of $\{(\rho,r):1<\rho<r\}$ under $\alpha$; `IsApproxWMMS I β A` means $v_i(A_i)\le\beta\,\mathrm{WMMS}_i$ for all $i$.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Theorem 4.2 (Universal upper bound), p. 4: 'admits an α(ρ, r)-WMMS allocation for every r > ρ > 1. In particular, for every fixed ε > 0, an (α⋆ + ε)-WMMS allocation can be computed ...' (existential part), with α(ρ,r) eq. (3) and α⋆ = min α (p. 4).

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

theorem exists_alpha_star_eps_wmms (ε : ℝ) (hε : 0 < ε) {N M : Type} [Fintype N] [DecidableEq N]
    [Nonempty N] [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance N M) (hI : I.Valid) :
    ∃ A : M → N, IsApproxWMMS I
      (sInf ((fun p : ℝ × ℝ => p.1 + (1 + Real.log (p.2 / p.1)) / ((1 + Real.log p.1) / p.1 - 1 / p.2)) ''
          {p : ℝ × ℝ | 1 < p.1 ∧ p.1 < p.2}) + ε) A := by sorry

end ChoresWMMS
