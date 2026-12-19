-- Prove2me | Theorems.hex_33.hex_67.Thm_DerivativeChainPrefixLaws_bounded_fiber_concave_min_sparse
-- name    : DerivativeChainPrefixLaws.bounded_fiber_concave_min_sparse
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:01.973016+00:00
-- url     : https://prove2.me/theorems/336770e8-bd8b-477a-b318-5c96be16d66f
-- title:
--   A bounded nonnegative fiber has a sparse concave minimizer
-- statement:
--   Let $I$ be finite and $F$ a finite-dimensional real normed space. Let $A:\mathbb R^I\to F$ be linear. Suppose $P=\{w\ge0:Aw=b\}$ is nonempty and every coordinate of every $w\in P$ is bounded above by a prescribed $B_i$. If $f:\mathbb R^I\to\mathbb R$ is continuous on all of $\mathbb R^I$ and concave on $P$, it attains its minimum at some $p\in P$ satisfying
--   $$|\{i:p_i\ne0\}|\le\dim_{\mathbb R}F.$$
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/ConcaveMinimum.lean, lines 37-51, SHA-256 3918afe8a79932713b8f0bff5394276f891dcce064c1a3ab09daaf3703cdba86. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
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
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.bounded_fiber_concave_min_sparse {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (B p0 : ι → ℝ)
    (h0 : (∀ i,0 ≤ p0 i) ∧ A p0=b)
    (hbound : ∀ w : ι → ℝ,(∀ i,0 ≤ w i) → A w=b → ∀ i,w i ≤ B i)
    (f : (ι → ℝ) → ℝ) (hcont : Continuous f)
    (hconc : ConcaveOn ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b} f) :
    ∃ p : ι → ℝ,(∀ i,0 ≤ p i) ∧ A p=b ∧
      Fintype.card {i : ι // p i ≠ 0} ≤ Module.finrank ℝ F ∧
      ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → f p ≤ f q := by sorry
