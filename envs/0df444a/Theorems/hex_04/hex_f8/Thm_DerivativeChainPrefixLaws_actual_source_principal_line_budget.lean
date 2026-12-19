-- Prove2me | Theorems.hex_04.hex_f8.Thm_DerivativeChainPrefixLaws_actual_source_principal_line_budget
-- name    : DerivativeChainPrefixLaws.actual_source_principal_line_budget
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:32:20.229193+00:00
-- url     : https://prove2.me/theorems/04f88d47-b6eb-5284-a786-cb2b4374d04a
-- title:
--   Transverse variance budget for one-step derivative kernels
-- statement:
--   **Setting.** Let $a=(a_0,\dots,a_n)$ be complex numbers, repeats allowed, and $p=\prod_i(X-a_i)$, with centroid $\bar a=\frac1{n+1}\sum_i a_i$. A *uniform derivative tower* of $a$ is a family of rows $r_k\in\mathbb C^{k+1}$ with $r_n=a$ such that, for every $k<n$, $r_k$ lists the roots of the derivative of $\prod_i(X-r_{k+1,i})$ with multiplicity, and there is a nonnegative matrix $K_k$ with unit row sums, $\sum_jK_k(i,j)\,r_{k+1,j}=r_{k,i}$ and $\frac1{k+1}\sum_iK_k(i,j)=\frac1{k+2}$.
--
--   For weights $w$, points $z_i$ and a centre $u$, let $\Sigma_w(z;u)=\sum_iw_i\,v_iv_i^{\mathsf T}$, where $v_i\in\mathbb R^2$ is the real vector of $z_i-u$. Let $\tau_w(z;u)=\tfrac12\big(\sum_iw_i|z_i-u|^2-|\sum_iw_i(z_i-u)^2|\big)$ and $\Sigma_a=\frac1{n+1}\sum_iv_iv_i^{\mathsf T}$ for $z=a$, $u=\bar a$.
--
--   **Claim.** There is a uniform derivative tower of $a$, with kernels $K_k$ as above, with these properties. For each $k<n$ and each $i\le k$, write $\tau_{k,i}=\tau_{K_k(i,\cdot)}(r_{k+1};r_{k,i})$. Then $\tau_{k,i}$ is the $K_k(i,\cdot)$-variance of $r_{k+1}-r_{k,i}$ in some unit direction (the second column of an orthogonal matrix $U_{k,i}$), and it is at most the variance in every unit direction. Moreover
--   $$\sum_{k<n}\frac1{k+1}\sum_{i\le k}\tau_{k,i}\le\sqrt{\det\Sigma_a}.$$
-- source:
--   Derivative-chain formalization, Lean module ActualPrincipalLineBudget (October 2026).

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
import Definitions.hex_6d.hex_6e.Def_DerivativeChainAnalytic_CovarianceArea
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
open Matrix DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.actual_source_principal_line_budget (n : ℕ) (a : Fin (n+1) → ℂ) :
    ∃ (r : ComplexRootRows) (K : (k : ℕ) → Fin (k+1) → Fin (k+2) → ℝ)
      (U : UniformTransitionNode n → Matrix (Fin 2) (Fin 2) ℝ),
      r n=a ∧ (∀ k<n,UniformPolynomialStep r k) ∧
      (∀ k<n,(∀ i j,0 ≤ K k i j) ∧ (∀ i,∑ j,K k i j=1) ∧
        (∀ i,∑ j,(K k i j:ℂ)*r (k+1) j=r k i) ∧
        (∀ j,(∑ i,(k+1:ℝ)⁻¹*K k i j)=(k+2:ℝ)⁻¹)) ∧
      (∀ s : UniformTransitionNode n,(U s).transpose*U s=1 ∧ U s*(U s).transpose=1 ∧
        (∑ j,K s.1.val s.2 j*(∑ p : Fin 2,U s p 1*
          planarVector (r (s.1.val+1) j-r s.1.val s.2) p)^2)=
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ∧
        (∀ v : Fin 2 → ℝ,v ⬝ᵥ v=1 →
          momentTransverseVariance (K s.1.val s.2) (r (s.1.val+1)) (r s.1.val s.2) ≤
            v ⬝ᵥ (conditionalCovariance (K s.1.val) (r s.1.val) (r (s.1.val+1)) s.2*ᵥv))) ∧
      (∑ k : Fin n,∑ i : Fin (k.val+1),(k.val+1:ℝ)⁻¹*
        momentTransverseVariance (K k.val i) (r (k.val+1)) (r k.val i)) ≤
        matrixArea (centeredMomentMatrix (fun _ : Fin (n+1) => (n+1:ℝ)⁻¹) a (complexCentroid a)) := by sorry
