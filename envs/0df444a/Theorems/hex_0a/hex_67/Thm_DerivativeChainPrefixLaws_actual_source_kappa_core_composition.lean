-- Prove2me | Theorems.hex_0a.hex_67.Thm_DerivativeChainPrefixLaws_actual_source_kappa_core_composition
-- name    : DerivativeChainPrefixLaws.actual_source_kappa_core_composition
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:08:41.803524+00:00
-- url     : https://prove2.me/theorems/0a673d29-7d74-520e-a520-3d51201edfcc
-- title:
--   Composition bound for the variance-normalized chain cost
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$. Weights $w$ on a row $b$ are *balanced at $u$* if $w_i\ge0$, $\sum w_i=1$ and $\sum w_ib_i=u$.
--
--   For a row $b$ with centroid $\bar b$ let
--   $$\kappa(b)=\inf_w\frac{\sum_iw_iE_b(b_i)^2}{\sum_iw_i|b_i-\bar b|^2}$$
--   over weights $w$ balanced at $\bar b$ with nonzero denominator, and $\kappa(b)=0$ if there are none.
--
--   **Claim.** There is a uniform derivative tower of $a$ such that for every $m\le n$ the row $r_m$ has centroid $\bar a$ and
--   $$\kappa(a)\le\kappa(r_m)+(n-m).$$
--   If all points of $r_m$ coincide, then $\kappa(a)\le n-m$.
-- source:
--   Derivative-chain formalization, Lean module KappaTowerComposition (October 2026).

import Mathlib
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainFiniteHistory
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_kappa_core_composition (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k < n,UniformPolynomialStep r k) ∧
      ∀ m ≤ n,complexCentroid (r m)=complexCentroid a ∧
        kappa a ≤ kappa (r m)+((n-m:ℕ):ℝ) ∧
        ((∀ i,r m i=complexCentroid (r m)) → kappa a ≤ ((n-m:ℕ):ℝ)) := by sorry
