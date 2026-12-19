-- Prove2me | Theorems.hex_02.hex_e2.Thm_DerivativeChainRegularStar_regular_anchor_sharp_isLUB
-- name    : DerivativeChainRegularStar.regular_anchor_sharp_isLUB
-- status  : Proved
-- author  : @labuka
-- created : 2026-12-19T06:50:07.365972+00:00
-- url     : https://prove2.me/theorems/02e2f016-8453-5a4c-8c89-c2ccb89c3477
-- title:
--   Sharp anchor constant $\pi/(4-\pi)$ for powers of $X^d-1$
-- statement:
--   **Notation.** For polynomials $P,Q$, let $S(P,Q)=\sum_{x}\sum_{y}|x-y|$ over the roots $x$ of $P$ and $y$ of $Q$, with multiplicity. Let $\hat p=p'/\deg p$ be the normalized derivative. $W_1(P,Q)$ is the minimal transport cost for $|x-y|$ between the uniform root distributions of $P$ and $Q$ (with multiplicity). Put $A(p)=\dfrac{S(p,p)-S(p,\hat p)}{\deg p}$.
--
--   **Claim.** Over all $p=(X^d-1)^M$ with $d\ge2$ and $M\ge1$,
--   $$\sup_p\frac{(\deg p-1)\,W_1(p,\hat p)}{A(p)}=\frac{\pi}{4-\pi}.$$
--
--   This concerns only the stated family.
-- source:
--   Derivative-chain formalization, Lean module RegularStarSharpSup (October 2026).

import Mathlib
import Definitions.hex_74.hex_a5.Def_DerivativeChainAnalytic_RegularStarStatements
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainRegularStar
end DerivativeChainRegularStar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators Topology
open Filter Polynomial DerivativeChainContinuation DerivativeChainDivisorAnchor DerivativeChainGiniFamily
open DerivativeChainRegularStar

theorem DerivativeChainRegularStar.regular_anchor_sharp_isLUB  :
    IsLUB regularAnchorValues starSharpConstant := by sorry
