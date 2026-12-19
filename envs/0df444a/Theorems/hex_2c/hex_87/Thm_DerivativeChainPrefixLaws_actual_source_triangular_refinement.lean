-- Prove2me | Theorems.hex_2c.hex_87.Thm_DerivativeChainPrefixLaws_actual_source_triangular_refinement
-- name    : DerivativeChainPrefixLaws.actual_source_triangular_refinement
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:33:57.622088+00:00
-- url     : https://prove2.me/theorems/2c87bb46-b639-5d17-a363-84c8ce07da0f
-- title:
--   Refining derivative kernels into at most three-point laws with an area budget
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   For weights $w$, points $z_i$ and a centre $u$, let $\Sigma_w(z;u)=\sum_iw_i\,v_iv_i^{\mathsf T}$, where $v_i\in\mathbb R^2$ is the real vector of $z_i-u$. Weights $w$ on a row $b$ are *balanced at $u$* if $w_i\ge0$, $\sum w_i=1$ and $\sum w_ib_i=u$.
--
--   **Claim.** There is a uniform derivative tower of $a$, with kernels $K_k$ as above, with these properties. For each $k<n$ and $i\le k$ there are finitely many weights $t_j\ge0$ with $\sum_jt_j=1$, and weights $p_j$ on $r_{k+1}$ balanced at $r_{k,i}$, each nonzero on at most three slots, with
--   $$K_k(i,\cdot)=\sum_jt_jp_j,\qquad A_{k,i}:=\sum_jt_j\sqrt{\det\Sigma_{p_j}(r_{k+1};r_{k,i})}\le\sqrt{\det\Sigma_{K_k(i,\cdot)}(r_{k+1};r_{k,i})}.$$
--   Moreover, with $\Sigma_a$ the uniform covariance of $a$ about $\bar a$,
--   $$\sum_{k<n}\frac1{k+1}\sum_{i\le k}A_{k,i}\le\sqrt{\det\Sigma_a}.$$
-- source:
--   Derivative-chain formalization, Lean module ActualTriangularRefinement (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
import Definitions.hex_12.hex_da.Def_DerivativeChainAnalytic_KappaDefinitions
import Definitions.hex_fe.hex_74.Def_DerivativeChainAnalytic_PrefixLawsStatements
import Definitions.hex_0f.hex_97.Def_DerivativeChainContinuation_CollinearTransport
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
open DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_triangular_refinement (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (κ : UniformTransitionNode n → Type) (inst : ∀ s,Fintype (κ s))
      (t : (s : UniformTransitionNode n) → κ s → ℝ)
      (p : (s : UniformTransitionNode n) → κ s → Fin (s.1.val+2) → ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(∀ j,0 ≤ t s j) ∧ (∑ j,t s j=1) ∧
        (∀ j,BalancedWeights (r (s.1.val+1)) (r s.1.val s.2) (p s j) ∧
          Fintype.card {i : Fin (s.1.val+2) // p s j i ≠ 0} ≤ 3) ∧
        (∑ j,t s j • p s j)=K s.1.val s.2 ∧
        (∑ j,t s j*matrixArea (centeredMomentMatrix (p s j) (r (s.1.val+1)) (r s.1.val s.2))) ≤
          matrixArea (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2)) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        (∑ j : κ ⟨k,i⟩,t ⟨k,i⟩ j*matrixArea (centeredMomentMatrix (p ⟨k,i⟩ j)
          (r (k.val+1)) (r k.val i)))) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by sorry
