-- Prove2me | Theorems.hex_3a.hex_5f.Thm_DerivativeChainPrefixLaws_extreme_nonnegative_fiber_support
-- name    : DerivativeChainPrefixLaws.extreme_nonnegative_fiber_support
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:03.20108+00:00
-- url     : https://prove2.me/theorems/3a5fa3f2-a2c7-42bc-9ea4-578fdcea7e71
-- title:
--   Extreme points of nonnegative linear fibers have small support
-- statement:
--   Let $I$ be finite, $F$ a finite-dimensional real vector space, and $A:\mathbb R^I\to F$ linear. Every extreme point $p$ of $\{w\ge0:Aw=b\}$ satisfies
--   $$|\{i:p_i\ne0\}|\le\dim_{\mathbb R}F.$$
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/SparseLinearFibers.lean, lines 45-77, SHA-256 22c8fe02e7b049d0aff1d320e6df55864f20e119e4f1ec00b033f9f7ad00b8f3. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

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

theorem DerivativeChainPrefixLaws.extreme_nonnegative_fiber_support {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F] [Module.Finite ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (b : F) (p : ι → ℝ)
    (hp : p ∈ Set.extremePoints ℝ {w : ι → ℝ | (∀ i,0 ≤ w i) ∧ A w=b}) :
    Fintype.card {i : ι // p i ≠ 0} ≤ Module.finrank ℝ F := by sorry
