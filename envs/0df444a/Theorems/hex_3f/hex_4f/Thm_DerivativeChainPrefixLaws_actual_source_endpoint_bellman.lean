-- Prove2me | Theorems.hex_3f.hex_4f.Thm_DerivativeChainPrefixLaws_actual_source_endpoint_bellman
-- name    : DerivativeChainPrefixLaws.actual_source_endpoint_bellman
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:05:36.877924+00:00
-- url     : https://prove2.me/theorems/3f4fbbe4-fcea-5dab-ba00-f151509b212f
-- title:
--   Bellman recurrence for least derivative-chain lengths
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$.
--
--   **Claim.** There is a uniform derivative tower of $a$ with $r_{0,0}=\bar a$ and $E_{r_0}(r_{0,0})=0$ such that for every $k<n$ and every $j$
--   $$E_{r_{k+1}}(r_{k+1,j})=\min_i\Big(E_{r_k}(r_{k,i})+|r_{k,i}-r_{k+1,j}|\Big).$$
-- source:
--   Derivative-chain formalization, Lean module EndpointBellmanRecurrence (October 2026).

import Mathlib
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_bb.hex_4c.Def_DerivativeChainContinuation_EndpointCost
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_endpoint_bellman (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      r 0 0=complexCentroid a ∧ complexEndpointCost (r 0) (r 0 0)=0 ∧
      ∀ k<n,∀ j : Fin (k+2),complexEndpointCost (r (k+1)) (r (k+1) j)=
        finiteEndpointCost (fun i => complexEndpointCost (r k) (r k i)) (r k) (r (k+1) j) := by sorry
