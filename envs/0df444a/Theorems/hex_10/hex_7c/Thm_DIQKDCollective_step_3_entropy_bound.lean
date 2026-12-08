-- Prove2me | Theorems.hex_10.hex_7c.Thm_DIQKDCollective_step_3_entropy_bound
-- name    : DIQKDCollective.step_3_entropy_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:51.088843+00:00
-- url     : https://prove2.me/theorems/107ce649-dae2-5377-879f-9b9b1ee62d9e
-- title:
--   Proof, Step 3 — the right-hand side of (7) is bounded by $F(S_\lambda)$
-- statement:
--   Let $\lambda=(\lambda_{\Phi^+},\lambda_{\Psi^-},\lambda_{\Phi^-},\lambda_{\Psi^+})$ be a probability vector with $\lambda_{\Phi^+}\ge\lambda_{\Psi^-}$ and $\lambda_{\Phi^+}\ge\lambda_{\Phi^-}\ge\lambda_{\Psi^+}$. Then
--   $$H(\lambda)-h(\lambda_{\Phi^+}+\lambda_{\Phi^-})\le F(S_\lambda),\qquad S_\lambda=2\sqrt2\sqrt{(\lambda_{\Phi^+}-\lambda_{\Psi^-})^2+(\lambda_{\Phi^-}-\lambda_{\Psi^+})^2},$$
--   where $F(s)=h\big((1+\sqrt{(s/2)^2-1})/2\big)$, with $F(s)=1$ for $s\le2$, $H$ is the Shannon entropy and $h$ the binary entropy, both in bits.
--
--   Differences from the source:
--   - generalization: F(s) = h((1 + √((s/2)² − 1))/2) only for s ≥ 2 (the root is undefined below 2) → F extended by Real.sqrt, so F(s) = 1 for |s| ≤ 2; reason: S_λ can be below 2 (e.g. λ uniform, S_λ = 0), where the printed F has the square root of a negative number; there F = 1 and the inequality holds because H(λ) ≤ h(λΦ+ + λΦ−) + 1. Where S_λ ≥ 2 it is the printed statement
-- source:
--   Acín, Brunner, Gisin, Massar, Pironio, Scarani, Device-independent security of quantum cryptography against collective attacks, arXiv:quant-ph/0702152v2, Proof, Step 3, bound of Eq. (7) by F(S_λ) (p. 3)

import Mathlib
import Definitions.hex_74.hex_bf.Def_DIQKDCollective_Attack
import Definitions.hex_5a.hex_56.Def_DIQKDCollective_Qubit
import Definitions.hex_66.hex_f3.Def_DIQKDCollective_Bound

open Matrix
open scoped ComplexOrder Kronecker

namespace DIQKDCollective

/-- **Proof, Step 3, bound of Eq. (7) by `F(S_λ)`** (p. 3). For ordered Bell weights `λ`,
`H(λ) − h(λ_{Φ⁺} + λ_{Φ⁻}) ≤ F(S_λ)` with
`S_λ = 2√2 √((λ_{Φ⁺} − λ_{Ψ⁻})² + (λ_{Φ⁻} − λ_{Ψ⁺})²)` and `F(s) = h((1 + √((s/2)² − 1))/2)`
(`F(s) = 1` for `s ≤ 2`). -/
theorem step_3_entropy_bound (lam : Fin 4 → ℝ) (hlam : IsProb4 lam) (hord : IsOrdered lam) :
    shannon lam - WildeQIT.binaryEntropy (lam 0 + lam 2) ≤ Fbound (Slam lam) := by sorry

end DIQKDCollective
