-- Prove2me | Theorems.hex_24.hex_ea.Thm_DerivativeChainPrefixLaws_actual_source_retained_prefix_bound
-- name    : DerivativeChainPrefixLaws.actual_source_retained_prefix_bound
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:12:16.529235+00:00
-- url     : https://prove2.me/theorems/24eab12c-ce81-5ad0-9878-72ae7f42c024
-- title:
--   Extending a finite law of chain prefixes to a full derivative chain
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$.
--
--   Let $o\in\mathbb C$, $R\ge0$ and $|a_j-o|\le R$ for all $j$.
--
--   **Claim.** There is a uniform derivative tower of $a$ with the following property. Let $m\le n$, and take any finite probability law on chains for $r_m$ that start at $\bar a$ and whose endpoints have mean $\bar a$. Let $C$ be its mean squared length and $V$ its mean squared endpoint distance from $\bar a$. Then $a$ has a derivative chain $z$ with
--   $$\mathrm{length}(z)\le\sqrt C+\sqrt{(n-m)\big(R^2-|\bar a-o|^2-V\big)} .$$
-- source:
--   Derivative-chain formalization, Lean module RetainedPrefixExtension (October 2026).

import Mathlib
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPhaseLock
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_retained_prefix_bound (n : ℕ) (a : Fin (n+1) → ℂ)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ j,‖a j-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,∀ {κ : Type} [Fintype κ]
        (L : FiniteBalancedHistoryLaw (r m) (complexCentroid a) κ),
        ∃ z : Fin (n+1) → ℂ,IsChain a z ∧
          chainCost z ≤ Real.sqrt L.meanSquareCost+
            Real.sqrt (((n-m:ℕ):ℝ)*(R^2-‖complexCentroid a-o‖^2-L.endpointVariance)) := by sorry
