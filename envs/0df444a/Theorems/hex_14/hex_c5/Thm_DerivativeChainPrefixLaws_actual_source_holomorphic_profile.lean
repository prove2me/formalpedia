-- Prove2me | Theorems.hex_14.hex_c5.Thm_DerivativeChainPrefixLaws_actual_source_holomorphic_profile
-- name    : DerivativeChainPrefixLaws.actual_source_holomorphic_profile
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:07:03.825889+00:00
-- url     : https://prove2.me/theorems/14c5263f-59a6-5084-851b-2f0a1b1fd4d9
-- title:
--   The holomorphic second moment grows linearly along the derivative tower
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   **Claim.** There is a uniform derivative tower of $a$ with $r_{0,0}=\bar a$. With $M_k=\frac1{k+1}\sum_i(r_{k,i}-\bar a)^2$, it satisfies
--   $$M_k=k\,M_1\qquad(0\le k\le n).$$
-- source:
--   Derivative-chain formalization, Lean module UniformHolomorphicMoment (October 2026).

import Mathlib
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_8d.hex_71.Def_DerivativeChainContinuation_Covariance
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_holomorphic_profile (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ j<n,UniformPolynomialStep r j) ∧ r 0 0=complexCentroid a ∧
      ∀ k≤n,holomorphicMoment (fun i => r k i-r 0 0)=
        (k:ℂ)*holomorphicMoment (fun i => r 1 i-r 0 0) := by sorry
