-- Prove2me | Theorems.hex_07.hex_bd.Thm_DerivativeChainPrefixLaws_three_parent_covariance_det
-- name    : DerivativeChainPrefixLaws.three_parent_covariance_det
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:44:18.202348+00:00
-- url     : https://prove2.me/theorems/07bd5643-c7b6-4362-80ae-9335b6504665
-- title:
--   The three-point centered moment determinant is a weighted triangle-area square
-- statement:
--   Let $z_0,z_1,z_2\in\mathbb C$ and real weights $w_0,w_1,w_2$ satisfy $\sum_iw_i=1$ and $\sum_iw_i z_i=u$. For the centered moment matrix $C=\sum_iw_i v_i v_i^{\mathsf T}$ with $v_i=(\Re(z_i-u),\Im(z_i-u))$,
--   $$\det C=w_0w_1w_2\,\det(z_1-z_0,z_2-z_0)^2.$$
--   Complex numbers in the last determinant are identified with planar real vectors. Nonnegative weights are not required.
-- source:
--   New frozen formal source submission_sync/new_formal/prefix_laws/TriangleCovariance.lean, lines 10-23, SHA-256 5d7db7869e39b39867d72769968d0e5c1da362762ef4b8bf03d4ebe384c6ef12. The source manifest pins the author receipts and analytic provenance. This new code is not attributed to the older public checkpoint. Shared canonical history and prefix interfaces. The phase26 and prefix-core19 frozen author manifests supply exact proof receipts and source provenance; no extension or new global U is included.

import Mathlib
import Definitions.hex_2f.hex_a3.Def_DerivativeChainAnalytic_ConditionalCovariance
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
open Matrix
open DerivativeChainPrefixLaws

theorem DerivativeChainPrefixLaws.three_parent_covariance_det (w : Fin 3 → ℝ) (z : Fin 3 → ℂ) (u : ℂ)
    (hs : ∑ i,w i=1) (hm : ∑ i,(w i:ℂ)*z i=u) :
    (centeredMomentMatrix w z u).det=w 0*w 1*w 2*
      ((z 1-z 0).re*(z 2-z 0).im-(z 1-z 0).im*(z 2-z 0).re)^2 := by sorry
