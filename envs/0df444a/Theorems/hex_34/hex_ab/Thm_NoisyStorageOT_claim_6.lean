-- Prove2me | Theorems.hex_34.hex_ab.Thm_NoisyStorageOT_claim_6
-- name    : NoisyStorageOT.claim_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:26.767522+00:00
-- url     : https://prove2.me/theorems/34ab19fd-958a-5dac-832c-540019dadccc
-- title:
--   Claim 6: every maximizer of $C$ is $F=\beta I+(\alpha-\beta)|\varphi\rangle\langle\varphi|$ with $|\varphi\rangle=g|0\rangle_B$, $g\in G$
-- statement:
--   Let $r\in[0,1]$ and let $F$ maximize $C$ over $F\succeq0$ with $\mathrm{Tr}F^2=\tfrac12$. Then there are reals $\alpha,\beta$ and $g\in\{I,X,Z,XZ\}$ with
--   $$F=\beta I+(\alpha-\beta)|\varphi\rangle\langle\varphi|,\qquad|\varphi\rangle=g(\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle).$$
--
--   Differences from the source:
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - reading: "Let $F$ be the operator that maximizes $C(F)$, and write $F$ as in Eq. (B2). Then $|\varphi\rangle=g(\cos(\pi/8)|0\rangle+\sin(\pi/8)|1\rangle)$" → every maximizer has a decomposition (B2) with $|\varphi\rangle=g|0\rangle_B$; reason: maximizers are not unique; for $F=cI$ every $|\varphi\rangle$ is a valid choice in (B2), so the claim asserts that such a decomposition exists (the projector $|\varphi\rangle\langle\varphi|$ does not see a global phase)
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 6 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_6

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 6 (Appendix B, p. 13).

"Claim 6 Let `F` be the operator that maximizes `C(F)`, and write `F` as in Eq. (B2). Then
`|φ⟩ = g(cos(π/8)|0⟩ + sin(π/8)|1⟩)`, for some `g ∈ {I, X, Z, XZ}`."

Every maximizer has a decomposition (B2) `F = βI + (α − β)|φ⟩⟨φ|` with `|φ⟩ = g|0⟩_B`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_6 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (F : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsMaximizerC r F) :
    ∃ (α β : ℝ) (j : Fin 4),
      F = (β : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((α - β : ℝ) : ℂ) • ketbra (pauliG j *ᵥ breidbart0) := by sorry

end NoisyStorageOT
