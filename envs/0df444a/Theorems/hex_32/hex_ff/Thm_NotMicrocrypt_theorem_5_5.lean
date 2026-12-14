-- Prove2me | Theorems.hex_32.hex_ff.Thm_NotMicrocrypt_theorem_5_5
-- name    : NotMicrocrypt.theorem_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:56.100742+00:00
-- url     : https://prove2.me/theorems/32ff12b9-e7c6-5b78-a80f-b98b64593d67
-- title:
--   Theorem 5.5 — $1-|\langle\phi|\psi\rangle|^2\le100(t+g)^2$
-- statement:
--   Let $|\psi\rangle,|\phi\rangle$ be normalized pure states on a finite set $X$, with basis distributions $p,r$, and let $q$ be any probability distribution on $X$. Write $g=H(p,q)$ and $t=H(R_{\psi,q},R_{\phi,q})$, where $R$ is the outcome law of the controlled-swap measurement $M$ and $H$ is the Hellinger distance without a factor $1/2$. Then
--   $$1-|\langle\phi|\psi\rangle|^2\le100(t+g)^2.\qquad(25)$$
--
--   Differences from the source:
--   - generalization: states on X = {0,1}^n → states on any finite set X; reason: specializes at X = {0,1}^n; the argument uses only finiteness
-- source:
--   Gulati, Khurana, Tomer, How Not to Build Microcrypt, arXiv:2609.30253v1, Theorem 5.5, p. 20

import Mathlib
import Definitions.hex_21.hex_86.Def_NotMicrocrypt_SwapMeas

open scoped BigOperators Matrix ComplexOrder

namespace NotMicrocrypt

/-- **Theorem 5.5**, arXiv:2609.30253v1, p. 20. Let `|ψ⟩, |ϕ⟩` be normalized pure states on a finite set
`X`, with basis distributions `p, r`, and let `q` be any probability distribution on `X`. Write
`g := H(p, q)`, `t := H(R_{ψ,q}, R_{ϕ,q})`. Then `1 − |⟨ϕ|ψ⟩|² ≤ 100 (t + g)²` (25). -/
theorem theorem_5_5 {X : Type} [Fintype X] [DecidableEq X] (ψ ϕ : X → ℂ)
    (hψ : IsUnitVec ψ) (hϕ : IsUnitVec ϕ) (q : X → ℝ) (hq : IsDist q) :
    1 - ‖inner ϕ ψ‖ ^ 2 ≤ 100 * (hell (R ψ q) (R ϕ q) + hell (basisDist ψ) q) ^ 2 := by sorry

end NotMicrocrypt
