-- Prove2me | Theorems.hex_02.hex_95.Thm_FourBlockIP_Prop12_binary_forcing
-- name    : FourBlockIP.Prop12.binary_forcing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:28.199581+00:00
-- url     : https://prove2.me/theorems/0295d78a-4e08-5f52-92a8-9da7b951183a
-- title:
--   Proposition 12 of KLL: binary $x=\frac12(I+S)u$ forces $(x,u)\in\{(0,0),(1,1)\}$
-- statement:
--   Let $k\ge1$, let $S$ be the cyclic shift on $\mathbb Z/k\mathbb Z$, and let $x,u\in\{0,1\}^k$ satisfy
--
--   $$x=\tfrac12(I+S)u,\qquad\text{i.e.}\qquad2x_i=u_i+u_{(i+1)\bmod k}\quad(i\in[k]).$$
--
--   Then either $x=u=\mathbf 0$ or $x=u=\mathbf 1$.
--
--   In the proof of Proposition 12 of Koutecký–Lassota–Ligthart, this shows that the only nonzero binary point that could appear in an integer decomposition of $(x^*,u^*,s^*)$ is $x=u=\mathbf 1$. That point forces a negative slack and contradicts the IDP of $M\cdot P_{b^*}$ for $M\le T$. The same forcing is used to compute the value function $h(t)=\min\{|2T+1-t|,|t|\}$.
--
--   **Formalization Note** Indices are `Fin (n+1)` ($k=n+1$) and the shift is `finRotate (n+1)` ($i\mapsto i+1$ mod $k$); binary vectors are natural-number vectors bounded by $1$.
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 19, proof of Proposition 12: 'This point satisfies Qx = u, implying x = 1/2 (I + S)u, i.e., x_i = 1/2 u_i + 1/2 u_{(i+1) mod k} for i ∈ [k]. Since x and u are binary, this fixes x_i = u_i = u_{(i+1) mod k} for all i ∈ [k]. Hence (x, u) ∈ {(0,0), (1,1)}.'

import Mathlib

namespace FourBlockIP.Prop12

theorem binary_forcing (n : ℕ) (x u : Fin (n + 1) → ℕ) (hx : ∀ i, x i ≤ 1) (hu : ∀ i, u i ≤ 1)
    (h : ∀ i, 2 * x i = u i + u (finRotate (n + 1) i)) :
    (∀ i, x i = 0 ∧ u i = 0) ∨ (∀ i, x i = 1 ∧ u i = 1) := by sorry

end FourBlockIP.Prop12
