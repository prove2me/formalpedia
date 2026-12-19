-- Prove2me | Theorems.hex_35.hex_d0.Thm_DerivativeChainPhaseLock_noncollapsed_zero_center_counterexample
-- name    : DerivativeChainPhaseLock.noncollapsed_zero_center_counterexample
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T10:53:27.340759+00:00
-- url     : https://prove2.me/theorems/35d0d066-d657-4650-a357-8179faefd001
-- title:
--   A noncollapsed quartic refutes unqualified zero-center cluster balance
-- statement:
--   For $p(z)=z^4-1$, the polynomial is monic of degree four, all its source roots are simple and have modulus one, and $p(0)\ne0$. Nevertheless its derivative-root multiset is $A=\{0,0,0\}$, while its normalized Appell coefficients of indices one and three vanish. With the cluster imbalance $I(A,B)=|A|-|B|$ and error budget
--
--   $$E(A,B,Z;q,\varepsilon,\rho)=(|A|+|B|)((1+\varepsilon)^q-1)+|Z|\rho^q,$$
--
--   all three derivative slots lie at zero, but $|I(A,\varnothing)|=3$ and $E(A,\varnothing,\varnothing;3,0,0)=0$. Thus the corresponding imbalance inequality fails. This is an exact counterexample to that zero-center balance assertion, not to either unrestricted chain question.
-- source:
--   New frozen formal source submission_sync/new_formal/phase_lock/ZeroCenterBoundary.lean, lines 6-44, SHA-256 418fabc7912b351d0b02afebaa475c42b7067b0a56aeb596d48cca0e99ab86a8. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_f3.hex_20.Def_DerivativeChainAnalytic_MomentErrorBounds
import Definitions.hex_92.hex_06.Def_DerivativeChainContinuation_AppellCoefficients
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
open Polynomial DerivativeChainContinuation
open DerivativeChainPhaseLock

theorem DerivativeChainPhaseLock.noncollapsed_zero_center_counterexample :
    let p : Polynomial ℂ := X^4-1;
    let A := p.derivative.roots;
    p.Monic ∧ p.natDegree=4 ∧
      (∀ z : ℂ,p.eval z=0 → ‖z‖=1 ∧ p.derivative.eval z ≠ 0) ∧
      p.eval 0 ≠ 0 ∧ A=Multiset.replicate 3 0 ∧
      (∀ z∈A,‖z-(0:ℂ)‖ ≤ 0) ∧ appellCoefficients p 1=0 ∧ appellCoefficients p 3=0 ∧
      |clusterImbalance A 0|=3 ∧ clusterErrorBudget A 0 0 3 0 0=0 ∧
      ¬ |clusterImbalance A 0| ≤ clusterErrorBudget A 0 0 3 0 0 := by sorry
