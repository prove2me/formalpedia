-- Prove2me | Theorems.hex_43.hex_91.Thm_DerivativeChainPrefixLaws_finite_linear_duality_of_min
-- name    : DerivativeChainPrefixLaws.finite_linear_duality_of_min
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:03.537196+00:00
-- url     : https://prove2.me/theorems/4391026c-be11-4f7d-91b8-322dd60e4f1b
-- title:
--   An attaining dual functional for a strictly feasible finite linear program
-- statement:
--   Let $I$ be finite, $F$ a real vector space, and $A:\mathbb R^I\to F$ and $c:\mathbb R^I\to\mathbb R$ linear. Suppose $p\ge0$, $Ap=b$, there is $p_0>0$ with $Ap_0=b$, and $p$ minimizes $c$ on $\{q\ge0:Aq=b\}$. Then a linear functional $y:F\to\mathbb R$ exists with
--   $$y(b)=c(p),\qquad y(Aq)\le c(q)\quad(q\ge0).$$
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/LinearDuality.lean, lines 9-68, SHA-256 05519772f0a8aaa698256499a05483dae3ecbc28225a34eb646c5af8e0e45519. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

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

theorem DerivativeChainPrefixLaws.finite_linear_duality_of_min {ι F : Type*} [Fintype ι]
    [AddCommGroup F] [Module ℝ F]
    (A : (ι → ℝ) →ₗ[ℝ] F) (c : (ι → ℝ) →ₗ[ℝ] ℝ) (b : F) (p p0 : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hA : A p=b) (hA0 : A p0=b) (hpos : ∀ i,0 < p0 i)
    (hmin : ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → A q=b → c p ≤ c q) :
    ∃ y : F →ₗ[ℝ] ℝ,y b=c p ∧ ∀ q : ι → ℝ,(∀ i,0 ≤ q i) → y (A q) ≤ c q := by sorry
