-- Prove2me | Theorems.hex_02.hex_a0.Thm_LocalInfoDeficit_bell_diagonal_oneway_additive
-- name    : LocalInfoDeficit.bell_diagonal_oneway_additive
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:07.955094+00:00
-- url     : https://prove2.me/theorems/02a0d65d-a382-5ec7-a340-9cdd5b39f330
-- title:
--   Section XIV B — one-way deficits of Bell-diagonal states are additive, $\Delta^\to_{cl}=C_{HV}$, and pure ancillas at Alice do not help
-- statement:
--   Let $\rho$ be a two-qubit Bell-diagonal state and $n\ge1$. Alice holds her $n$ qubits of $\rho^{\otimes n}$ jointly and measures them in any orthonormal basis of $(\mathbb C^2)^{\otimes n}$. Then:
--
--   1. $\Delta^\to(\rho^{\otimes n})=n\,\Delta^\to(\rho)$;
--   2. $\Delta^\to_{cl}(\rho^{\otimes n})=n\,\Delta^\to_{cl}(\rho)$;
--   3. $\Delta^\to_{cl}(\rho^{\otimes n})=C_{HV}(\rho^{\otimes n})$;
--   4. for every $k$, $\Delta^\to(\rho^{\otimes n}\otimes|0^k\rangle\langle0^k|_A)=n\,\Delta^\to(\rho)$: borrowing $k$ pure qubits at Alice does not help.
--
--   Differences from the source:
--   - reading: 'for Bell diagonal states the deficit is equal to CHV' → clause 3, ∆cl→(ρ^{⊗n}) = C_HV(ρ^{⊗n}) with C_HV over projective measurements of Alice's space; reason: the argument is about the one-way classical deficit (86) of n copies; p. 29 takes C_HV over projective measurements on a suitably enlarged space
--   - reading: 'borrowing pure qubits does not help' → clause 4: k ≥ 0 pure qubits added to Alice's side, Alice measuring her whole enlarged space; reason: Alice is the measuring party of the one-way scenario; 'cannot decrease quantum deficit' together with the trivial upper bound gives equality
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section XIV B, additivity for Bell diagonal states, p. 30

import Mathlib
import Definitions.hex_fa.hex_fd.Def_LocalInfoDeficit_OneWay
import Definitions.hex_c6.hex_2f.Def_LocalInfoDeficit_Bell

open Matrix

namespace LocalInfoDeficit

/-- **Additivity of one-way deficits for Bell-diagonal states** (arXiv:quant-ph/0410090v1, Section XIV B, p. 30; announced
in Section IX A, p. 23). For a two-qubit Bell-diagonal state `ρ` and every `n ≥ 1`, with Alice holding
her `n` qubits of `ρ^{⊗n}` jointly: (a) the one-way quantum deficit is additive,
`∆→(ρ^{⊗n}) = n ∆→(ρ)`; (b) the one-way classical deficit is additive,
`∆cl→(ρ^{⊗n}) = n ∆cl→(ρ)`; (c) it equals the Henderson-Vedral measure,
`∆cl→(ρ^{⊗n}) = C_HV(ρ^{⊗n})`; (d) borrowing `k` pure qubits at Alice does not help,
`∆→(ρ^{⊗n} ⊗ |0^k⟩⟨0^k|_A) = n ∆→(ρ)`. -/
theorem bell_diagonal_oneway_additive (p : Fin 4 → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : ∑ i, p i = 1) (n : ℕ) (hn : 1 ≤ n) :
    oneWay (bipTpow (bellMix p) n) = n * oneWay (bellMix p) ∧
    oneWayClassical (bipTpow (bellMix p) n) = n * oneWayClassical (bellMix p) ∧
    oneWayClassical (bipTpow (bellMix p) n) = chv (bipTpow (bellMix p) n) ∧
    ∀ k : ℕ, oneWay (ancAlice (bipTpow (bellMix p) n) k) = n * oneWay (bellMix p) := by sorry

end LocalInfoDeficit
