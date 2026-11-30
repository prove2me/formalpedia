-- Prove2me | Theorems.hex_24.hex_ba.Thm_FourBlockIP_Prop9_radius_bound
-- name    : FourBlockIP.Prop9.radius_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:16:59.160475+00:00
-- url     : https://prove2.me/theorems/24ba0534-7aa3-5a52-a64d-80e9a1f4e243
-- title:
--   Radius of the aggregated global box for uniform linking blocks (Koutecký–Lassota–Ligthart, proof of Proposition 9)
-- statement:
--   Consider a 4-block integer program with global variables $x_0\in\mathbb Z^p$, local variables $x_1,\dots,x_n\in\mathbb Z^t$ and bounds $l=(l_0,l_1,\dots,l_n)\le x\le u=(u_0,u_1,\dots,u_n)$. In the proof of Proposition 9 the global variables of the framework are $y=(x_0,z)$ with the aggregated vector $z=\sum_{i=1}^nx_i$, which ranges in the box $\sum_il_i\le z\le\sum_iu_i$. The radius of the resulting box of global variables is bounded by
--
--   $$\max\Big\{\|u_0-l_0\|_\infty,\ \Big\|\sum_{i=1}^n(u_i-l_i)\Big\|_\infty\Big\}\ \le\ (1+n)\,\|u-l\|_\infty .$$
--
--   Consequently $\log\rho=O(\log n+\log\|u-l\|_\infty)$, which is the logarithmic dependence on $n$ and on the bounds in the running time of Proposition 9.
--
--   **Formalization Note** $\|u-l\|_\infty$ is the platform's `domainLength` (the maximum of $|u_j-l_j|$ over all variables, $0$ when there are none); the two box widths on the left are `domainLength` of the global bounds and of the aggregated bounds.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block Integer Programming is in FPT (mission source), p. 15, proof of Proposition 9: 'We can take ρ ≤ max{‖u_0 − l_0‖∞, ‖Σ_{i∈[n]}(u_i − l_i)‖∞} ≤ (1 + n)‖u − l‖∞, implying log ρ = O(log(n) + log‖u − l‖∞).'

import Mathlib
import Definitions.hex_4e.hex_b3.Def_FourBlockIP_FPT_Data

namespace FourBlockIP.Prop9

open FourBlockIP.FPT

theorem radius_bound (I : Instance) :
    max (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℤ)
        (domainLength (fun j : Fin I.t => ∑ i, I.l (.inr (i, j)))
          (fun j => ∑ i, I.u (.inr (i, j))) : ℤ) ≤
      ((1 + I.n : ℕ) : ℤ) * (domainLength I.l I.u : ℤ) := by sorry

end FourBlockIP.Prop9
