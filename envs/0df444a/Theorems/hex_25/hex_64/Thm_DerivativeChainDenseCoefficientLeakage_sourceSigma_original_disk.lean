-- Prove2me | Theorems.hex_25.hex_64.Thm_DerivativeChainDenseCoefficientLeakage_sourceSigma_original_disk
-- name    : DerivativeChainDenseCoefficientLeakage.sourceSigma_original_disk
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:56:04.174921+00:00
-- url     : https://prove2.me/theorems/2564c096-21f4-5b5b-883f-2802fafd912b
-- title:
--   Root standard deviation bound in an arbitrary disk
-- statement:
--   Let $p\in\mathbb C[X]$ be monic of degree $n\ge1$ with centroid of roots $\bar p$, and let $\sigma^2=\frac1n\sum_{p(w)=0}|w-\bar p|^2$ (with multiplicity), $\sigma\ge0$.
--
--   **Claim.** If $R\ge0$ and every root of $p$ satisfies $|w-o|\le R$, then
--   $$\sigma\le\sqrt{R^2-|\bar p-o|^2}.$$
-- source:
--   Derivative-chain formalization, Lean module SourceVarianceDisk (October 2026).

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws DerivativeChainDivisorAnchor
open DerivativeChainDenseCoefficientLeakage

theorem DerivativeChainDenseCoefficientLeakage.sourceSigma_original_disk (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ z : ℂ,p.eval z=0 → ‖z-o‖ ≤ R) :
    sourceSigma p ≤ Real.sqrt (R^2-‖rootCentroid p-o‖^2) := by sorry
