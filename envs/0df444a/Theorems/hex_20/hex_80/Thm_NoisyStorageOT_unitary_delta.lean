-- Prove2me | Theorems.hex_20.hex_80.Thm_NoisyStorageOT_unitary_delta
-- name    : NoisyStorageOT.unitary_delta
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:14.260721+00:00
-- url     : https://prove2.me/theorems/20800fc6-2fa4-56d5-b3bd-07876fc038ed
-- title:
--   Sec. I: $\Delta(U)^2=1$ for a unitary super-operator
-- statement:
--   Let $S$ be a qubit channel acting as $S(\rho)=U\rho U^\dagger$ for a unitary $U$. Then $\Delta(S)^2=1$.
--
--   Differences from the source:
--   - reading: $\Delta$ is introduced only through the inequality (4) → $\Delta(S)=\sqrt{P_g(X|S(\sigma_+))P_g(X|S(\sigma_\times))}$, the tight value; reason: the paper's maximization of $\Delta$ (Theorem 2), Lemma 3 and the values on pp. 3, 5 and 7 are about the tight value
--   - encoding: unitary super-operator $U$ → a Kraus channel $S$ with $S(\rho)=U\rho U^\dagger$ for a unitary $U$; reason: the same map
-- source:
--   Wehner, Schaffner, Terhal, Cryptography from Noisy Storage, arXiv:0711.2895v3, Sec. I, ∆ of a unitary (p. 3)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_40.hex_39.Def_NoisyStorageOT_BB84

/-!
# NoisyStorageOT.unitary_delta

Wehner, Schaffner, Terhal, *Cryptography from Noisy Storage*, arXiv:0711.2895v3.

Sec. I, `Δ` of a unitary (p. 3).

"It is clear that for a unitary superoperator `U` we have `Δ(U)² = 1` which can be achieved."

`Δ` is the tight value `√(P_g(X|U(σ_+)) · P_g(X|U(σ_×)))`.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace NoisyStorageOT

theorem unitary_delta (S : WildeQIT.QChannel (Fin 2) (Fin 2))
    (hS : ∃ U ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∀ ρ, S.apply ρ = U * ρ * Uᴴ) :
    Delta S ^ 2 = 1 := by sorry

end NoisyStorageOT
