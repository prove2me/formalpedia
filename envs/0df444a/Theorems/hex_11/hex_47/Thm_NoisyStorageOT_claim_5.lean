-- Prove2me | Theorems.hex_11.hex_47.Thm_NoisyStorageOT_claim_5
-- name    : NoisyStorageOT.claim_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:23.651275+00:00
-- url     : https://prove2.me/theorems/11471cb1-6fee-56a8-aca0-073cd21b6c75
-- title:
--   Claim 5: every maximizer $F$ of $C$ has $\mathrm{Tr}(FY)=0$ ($|\varphi\rangle$ in the XZ plane)
-- statement:
--   Let $r\in[0,1]$ and let $F$ maximize $C$ over $F\succeq0$ with $\mathrm{Tr}F^2=\tfrac12$. Then $\mathrm{Tr}(FY)=0$. Equivalently, in the decomposition (B2) $F=\beta I+(\alpha-\beta)|\varphi\rangle\langle\varphi|$, the vector $|\varphi\rangle$ lies in the XZ plane of the Bloch sphere (or $\alpha=\beta$).
--
--   Differences from the source:
--   - reading: depolarizing parameter $r$, range not restated → $0\le r\le1$; reason: standing assumption of the depolarizing example (p. 4): $\mathcal N(\rho)=r\rho+(1-r)I/2$ with $r\in[0,1]$
--   - reading: "Let $F$ be the operator that maximizes $C(F)$" → every maximizer of $C$ over $F\succeq0$, $\mathrm{Tr}F^2=\tfrac12$; reason: the maximizer is not unique (the four conjugates $gFg^\dagger$ give the same value), so the claim is about each maximizer; maxima exist by compactness
--   - reading: $|\varphi\rangle$ lies in the XZ plane (i.e. $\mathrm{Tr}(FY)=0$) → $\mathrm{Tr}(FY)=0$; reason: the paper's own "i.e." form; it is equivalent for $\alpha\ne\beta$ and holds trivially for $F=cI$
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Claim 5 (proof of Theorem 2)

import Mathlib
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84
import Definitions.hex_9e.hex_4c.Def_NoisyStorageOT_Depolarizing
import Definitions.hex_d7.hex_03.Def_NoisyStorageOT_AppendixB

/-!
# NoisyStorageOT.claim_5

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Claim 5 (Appendix B, p. 12).

"Claim 5 Let `F` be the operator that maximizes `C(F)`, and write `F` as in Eq. (B2). Then `|φ⟩`
lies in the XZ plane in the Bloch sphere. (i.e. `Tr(FY) = 0`)."

Every maximizer of `C` over `F ⪰ 0`, `Tr F² = 1/2` satisfies `Tr(FY) = 0`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem claim_5 (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (F : Matrix (Fin 2) (Fin 2) ℂ)
    (hF : IsMaximizerC r F) :
    (F * pauliY).trace = 0 := by sorry

end NoisyStorageOT
