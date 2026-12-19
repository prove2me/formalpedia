-- Prove2me | Theorems.hex_03.hex_d4.Thm_DerivativeChainPrefixLaws_zero_determinant_source_covariance_tower_collinear
-- name    : DerivativeChainPrefixLaws.zero_determinant_source_covariance_tower_collinear
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:57:28.008484+00:00
-- url     : https://prove2.me/theorems/03d4d01f-4920-52d7-8cb9-e0d553d020a7
-- title:
--   Zero root covariance determinant makes every derivative row collinear
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   Let $\Sigma=\frac1{n+1}\sum_iv_iv_i^{\mathsf T}$, with $v_i\in\mathbb R^2$ the real vector of $a_i-\bar a$.
--
--   **Claim.** If $\det\Sigma=0$, then $a$ has a uniform derivative tower in which the points of every row $r_k$, $0\le k\le n$, lie on a common line.
-- source:
--   Derivative-chain formalization, Lean module ZeroAreaCollinearity (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.zero_determinant_source_covariance_tower_collinear (n : ℕ) (a : Fin (n+1) → ℂ)
    (hdet : (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)).det=0) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧ ∀ k≤n,OnComplexLine (r k) := by sorry
