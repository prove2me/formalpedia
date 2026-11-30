-- Prove2me | Theorems.hex_2a.hex_2e.Thm_MetricSelfDualCompletion_Completion_Host_AG_lam_poly_split
-- name    : MetricSelfDualCompletion.Completion.Host.AG.lam_poly_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:29:58.426752+00:00
-- url     : https://prove2.me/theorems/2a2ecbb6-2a0c-5288-94c8-983a096d7dce
-- title:
--   $\Lambda_\beta\bigl(\sum_j X^j\delta_j^Q\bigr)=\delta_0(\beta)^Q$
-- statement:
--   The local Cartier functional on a polynomial in Cartier-split form.
--
--   Let $K$ be a field of characteristic $2$, $t\ge0$, $Q=2^t$, $\beta\in K$, and let $\delta_0,\delta_1,\dots\in K[X]$. Put
--   $$p(X)=\sum_{j<Q}X^j\,\delta_j(X)^Q,$$
--   and let $p(\beta+s)\in K[[s]]$ be its Taylor expansion at $\beta$. With $\Lambda_\beta(y)=\sum_{l<Q}\beta^l[s^l]y$,
--   $$\Lambda_\beta\bigl(p(\beta+s)\bigr)=\delta_0(\beta)^{Q}.$$
--
--   This shows that the local functional $\Lambda_\beta$ at a point over $x_0=\beta$ computes the $Q$-th power of the value of the global $x_0$-adic Cartier coefficient $\delta_0=C(p)$. In the orthogonality argument for the explicit AG codes, it converts the fibre sums of generator values into values of a polynomial of degree at most $238$, to which the Lagrange residue identity applies.
-- source:
--   Stichtenoth, Algebraic Function Fields and Codes, §4.2 (Cartier operator and local expansions); Chao–Liu–Li–Ma–Wang, Quasilinear Encoding via Short Cartier Bases, §3

import Mathlib

namespace MetricSelfDualCompletion.Completion.Host.AG
open Finset
theorem lam_poly_split {K : Type} [Field K] [CharP K 2] (t : ℕ) (β : K) (δ : ℕ → Polynomial K) :
    ∑ l ∈ range (2 ^ t), β ^ l * PowerSeries.coeff l
        ((∑ j ∈ range (2 ^ t), Polynomial.X ^ j * δ j ^ (2 ^ t)).eval₂ PowerSeries.C
          (PowerSeries.C β + PowerSeries.X)) =
      (δ 0).eval β ^ (2 ^ t) := by sorry
end MetricSelfDualCompletion.Completion.Host.AG
