-- Prove2me | Theorems.hex_43.hex_16.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_shift_pow
-- name    : MetricSelfDualCompletion.Completion.Host.AG.lam_shift_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:04.085048+00:00
-- url     : https://prove2.me/theorems/431674bd-d907-58f1-b1ba-3b0395221ad3
-- title:
--   Local Cartier functional on $(\beta+s)^m$
-- statement:
--   Let $K$ be a field of characteristic $2$, let $t\ge0$ and $Q=2^t$, let $\beta\in K$, and let $0\le m<Q$. With $\Lambda_\beta(y)=\sum_{l<Q}\beta^l[s^l]y$ on $K[[s]]$,
--   $$\Lambda_\beta\bigl((\beta+s)^m\bigr)=\begin{cases}1,&m=0,\\0,&0<m<Q.\end{cases}$$
--
--   Indeed $[s^l](\beta+s)^m=\binom{m}{l}\beta^{m-l}$, so the sum equals $\beta^m\sum_{l\le m}\binom ml=2^m\beta^m$. In the AG construction, $(\beta+s)^m$ is the Taylor expansion of $x_0^m$ at a point over $x_0=\beta$. The lemma shows that $\Lambda_\beta$ kills $x_0^m$ for $0<m<Q$ and fixes $1$, which identifies the local Cartier functional with the global $x_0$-adic coefficient map.
-- source:
--   Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3 (Cartier operator, Taylor expansion at rational points); Stichtenoth, Algebraic Function Fields and Codes, §4.2 (Cartier operator)

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG
open PowerSeries Finset
theorem lam_shift_pow {K : Type} [Field K] [CharP K 2] (t m : ℕ) (hm : m < 2 ^ t) (β : K) :
    ∑ l ∈ range (2 ^ t), β ^ l * coeff l ((C β + X) ^ m) = if m = 0 then 1 else 0 := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
