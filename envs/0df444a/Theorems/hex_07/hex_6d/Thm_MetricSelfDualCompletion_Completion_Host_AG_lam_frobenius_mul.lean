-- Prove2me | Theorems.hex_07.hex_6d.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_frobenius_mul
-- name    : MetricSelfDualCompletion.Completion.Host.AG.lam_frobenius_mul
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:03.789266+00:00
-- url     : https://prove2.me/theorems/076d07c7-2f2d-5667-bc1f-50c065983967
-- title:
--   Local Cartier functional: pulling out $Q$-th powers
-- statement:
--   Let $K$ be a field of characteristic $2$, let $t\ge0$ and $Q=2^t$, and let $\beta\in K$. Define the $K$-linear functional
--   $$\Lambda_\beta(y)=\sum_{l<Q}\beta^{l}\,[s^l]\,y\qquad(y\in K[[s]]).$$
--   Then for all power series $c,y\in K[[s]]$,
--   $$\Lambda_\beta\bigl(c^{Q}\,y\bigr)=c(0)^{Q}\,\Lambda_\beta(y).$$
--
--   The reason is that in characteristic $2$ the $Q$-th power is additive, so $c^Q\equiv c(0)^Q \pmod{s^Q}$. The functional $\Lambda_\beta$ is the local form of the $Q$-fold Cartier coefficient map at a rational point with $x_0=\beta$ (local parameter $s=x_0-\beta$). This lemma says that $Q$-th powers can be pulled out of it, as for the global Cartier operator. It is used to evaluate the explicit AG generators $x_0^iC(x_0^jm_a)$ at good points.
-- source:
--   Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3 (Cartier operator, Taylor expansion at rational points); Stichtenoth, Algebraic Function Fields and Codes, §4.2 (Cartier operator)

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG
open PowerSeries Finset
theorem lam_frobenius_mul {K : Type} [Field K] [CharP K 2] (t : ℕ) (β : K) (c y : PowerSeries K) :
    ∑ l ∈ range (2 ^ t), β ^ l * coeff l (c ^ (2 ^ t) * y) =
      (constantCoeff c) ^ (2 ^ t) * ∑ l ∈ range (2 ^ t), β ^ l * coeff l y := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
