-- Prove2me | Theorems.hex_1a.hex_50.Thm_DerivativeChainPrefixLaws_partial_unitary_root_transport
-- name    : DerivativeChainPrefixLaws.partial_unitary_root_transport
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:15:08.441263+00:00
-- url     : https://prove2.me/theorems/1a5014ff-8e31-5c91-aa4d-b948a9eee3d5
-- title:
--   A partial isometry carrying roots to critical points
-- statement:
--   Let $n\ge1$, $a_0,\dots,a_n\in\mathbb C$ and $p=\prod_i(X-a_i)$.
--
--   **Claim.** There are $b_1,\dots,b_n\in\mathbb C$ and an $(n+1)\times n$ complex matrix $W$ with $\dfrac{p'}{n+1}=\prod_j(X-b_j)$ such that:
--
--   1. $W^*W=I$ and $WW^*=I-\frac1{n+1}\mathbf 1\mathbf 1^{\mathsf T}$;
--   2. $\sum_i|W_{ij}|^2=1$ and $\sum_i|W_{ij}|^2a_i=b_j$ for every $j$;
--   3. $\frac1n\sum_j|W_{ij}|^2=\frac1{n+1}$ for every $i$;
--   4. $W^*\,\mathrm{diag}(a)\,W$ is upper triangular with diagonal entries $b_j$.
-- source:
--   Derivative-chain formalization, Lean module PartialUnitaryTransport (October 2026).

import Mathlib
import Definitions.hex_03.hex_91.Def_DerivativeChainContinuation_CompressionGeometry
import Definitions.hex_16.hex_fc.Def_DerivativeChainContinuation_PolynomialMoments
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix Polynomial DerivativeChainContinuation
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.partial_unitary_root_transport (n : ℕ) (hn : 0<n) (a : Fin (n+1) → ℂ) :
    ∃ (b : Fin n → ℂ) (W : Matrix (Fin (n+1)) (Fin n) ℂ),
      monicDerivative (∏ i, (X-C (a i)))=(∏ j, (X-C (b j))) ∧
      W.conjTranspose*W=1 ∧ W*W.conjTranspose=centeringProjection (n+1) ∧
      (∀ j,∑ i,Complex.normSq (W i j)=1) ∧
      (∀ j,∑ i,(Complex.normSq (W i j):ℂ)*a i=b j) ∧
      (∀ i,(∑ j,(n:ℝ)⁻¹*Complex.normSq (W i j))=(n+1:ℝ)⁻¹) ∧
      (W.conjTranspose*diagonal a*W).IsUpperTriangular ∧
      (∀ j,b j=(W.conjTranspose*diagonal a*W) j j) := by sorry
