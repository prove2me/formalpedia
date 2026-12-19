-- Prove2me | Theorems.hex_43.hex_9e.Thm_DerivativeChainPrefixLaws_universal_two_history_collinear_prefix_law
-- name    : DerivativeChainPrefixLaws.universal_two_history_collinear_prefix_law
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:23:25.622138+00:00
-- url     : https://prove2.me/theorems/439efed7-bf86-596e-9831-23b0c015dc7c
-- title:
--   A two-history prefix law for polynomials with collinear roots
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   A *derivative chain* for $b=(b_0,\dots,b_m)$ is a sequence $z_0,\dots,z_m$ with $z_i$ a root of the $(m-i)$-th derivative of $\prod_j(X-b_j)$. Its length is $\sum_i|z_{i+1}-z_i|$, and $E_b(v)$ is the least length of a chain ending at $v=z_m$. Weights $w$ on a row $b$ are *balanced at $u$* if $w_i\ge0$, $\sum w_i=1$ and $\sum w_ib_i=u$.
--
--   Assume all $a_i$ lie on one line in the plane. Let $o\in\mathbb C$, $R\ge0$ and $|a_i-o|\le R$ for all $i$. For balanced weights $q$ on $r_m$ at $\bar a$ define
--   $$\Phi_m(q)=\sqrt{\sum_iq_iE_{r_m}(r_{m,i})^2}+\sqrt{(n-m)\Big(R^2-|\bar a-o|^2-\sum_iq_i|r_{m,i}-\bar a|^2\Big)} .$$
--
--   **Claim.** There is a uniform derivative tower of $a$ such that for every $m\le n$ the row $r_m$ has centroid $\bar a$ and there are balanced weights $p$ on $r_m$ at $\bar a$, nonzero on at most two slots, with:
--
--   1. $p$ minimizes $\Phi_m$ over all balanced weights, and $R^2-|\bar a-o|^2-\sum_ip_i|r_{m,i}-\bar a|^2\ge0$;
--   2. $p$ is the weight vector of a finite law of chains for $r_m$ starting at $\bar a$, whose $j$-th chain ends at $r_{m,j}$ and has the least length $E_{r_m}(r_{m,j})$;
--   3. the source $a$ has a derivative chain $z$ of length at most $\Phi_m(p)$.
-- source:
--   Derivative-chain formalization, Lean module CollinearUniversalPrefixLaw (October 2026).

import Mathlib
import Definitions.hex_ee.hex_00.Def_DerivativeChainAnalytic_FiniteBalancedHistoryLaw
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_7d.hex_72.Def_DerivativeChainAnalytic_RepeatedTwoPointStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
import Definitions.hex_b3.hex_94.Def_DerivativeChainContinuation_RealTransportComplete
import Definitions.hex_89.hex_ac.Def_DerivativeChainContinuation_UniformRootTower
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainContinuation DerivativeChainPrivate DerivativeChainFiniteHistory
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.universal_two_history_collinear_prefix_law (n : ℕ) (a : Fin (n+1) → ℂ)
    (hline : OnComplexLine a) (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (ha : ∀ i,‖a i-o‖ ≤ R) :
    ∃ r : ComplexRootRows,r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      ∀ m≤n,complexCentroid (r m)=complexCentroid a ∧
        ∃ (p : Fin (m+1) → ℝ)
          (L : FiniteBalancedHistoryLaw (r m) (complexCentroid (r m)) (Fin (m+1)))
          (z : Fin (n+1) → ℂ),
          BalancedWeights (r m) (complexCentroid (r m)) p ∧
          Fintype.card {i : Fin (m+1) // p i ≠ 0} ≤ 2 ∧ L.weights=p ∧
          (∀ j,L.paths j (Fin.last m)=r m j) ∧
          (∀ j,chainCost (L.paths j)=complexEndpointCost (r m) (r m j)) ∧
          0 ≤ R^2-‖complexCentroid (r m)-o‖^2-rootLawVariance (r m) p ∧
          (∀ q : Fin (m+1) → ℝ,BalancedWeights (r m) (complexCentroid (r m)) q →
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) q) ∧
          IsChain a z ∧ chainCost z ≤
            retainedPrefixObjective (fun i => (complexEndpointCost (r m) (r m i))^2)
              (fun i => ‖r m i-complexCentroid (r m)‖^2)
              (R^2-‖complexCentroid (r m)-o‖^2) ((n-m:ℕ):ℝ) p := by sorry
