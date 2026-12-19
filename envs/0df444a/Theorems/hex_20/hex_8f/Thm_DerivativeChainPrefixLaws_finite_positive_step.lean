-- Prove2me | Theorems.hex_20.hex_8f.Thm_DerivativeChainPrefixLaws_finite_positive_step
-- name    : DerivativeChainPrefixLaws.finite_positive_step
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:43:18.565637+00:00
-- url     : https://prove2.me/theorems/208f1853-5107-4fbc-8361-e01f3750be7d
-- title:
--   A positive feasible step in a finite nonnegative orthant
-- statement:
--   Let $I$ be finite and $p,v\in\mathbb R^I$. Suppose $p_i\ge0$ for every $i$ and $v_i\ge0$ whenever $p_i=0$. Then there exists $\varepsilon>0$ such that $p_i+\varepsilon v_i\ge0$ for every $i$.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/LinearOptimization.lean, lines 19-38, SHA-256 a93a5bc3c2a6d0b161fecb6c492d2c52100de7134211d79cef7b9bdeeb6f147c. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_8e.hex_d6.Def_DerivativeChainAnalytic_LinearOptimization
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
open scoped BigOperators Topology
open Filter
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.finite_positive_step {ι : Type*} [Fintype ι] (p v : ι → ℝ)
    (hp : ∀ i,0 ≤ p i) (hv : v ∈ inactiveCone p) :
    ∃ ε : ℝ,0 < ε ∧ ∀ i,0 ≤ p i+ε*v i := by sorry
