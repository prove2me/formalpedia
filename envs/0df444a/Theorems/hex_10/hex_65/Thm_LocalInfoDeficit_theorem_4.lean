-- Prove2me | Theorems.hex_10.hex_65.Thm_LocalInfoDeficit_theorem_4
-- name    : LocalInfoDeficit.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:35.672483+00:00
-- url     : https://prove2.me/theorems/1065e982-ad83-571e-bdfd-d161f05d1640
-- title:
--   Theorem 4 — local pure ancillas do not help: $I_l^\infty(\rho\otimes|0^k\rangle\langle0^k|)=I_l^\infty(\rho)+k$
-- statement:
--   Local pure ancillas do not help in distilling local information. Let $\rho$ be a state, $X$ a party and $k\ge0$, and let $\tau=\rho\otimes|0\dots0\rangle\langle0\dots0|$ add $k$ pure qubits per copy at party $X$. Then the regularized localisable informations
--
--   $$
--   I_l^\infty(\rho)=\lim_n\frac{I_l(\rho^{\otimes n})}n,\qquad I_l^\infty(\tau)=\lim_n\frac{I_l(\tau^{\otimes n})}n
--   $$
--
--   both exist, and
--
--   $$
--   I_l^\infty(\tau)=I_l^\infty(\rho)+k.
--   $$
--
--   The ancillas contribute only their own $k$ bits, so the regularized deficit does not change: $\Delta^\infty(\tau)=\Delta^\infty(\rho)$.
--
--   Differences from the source:
--   - reading: 'Local pure ancillas do not help in process of distilling local information' → for every party X and k ≥ 0, with k pure qubits per copy at X, both limits (14) exist and I_l∞(ρ ⊗ |0^k⟩⟨0^k|) = I_l∞(ρ) + k; reason: Section IV (p. 8) announces that the regularized deficit does not change upon adding a local pure ancilla, and IV E (p. 10) speaks of borrowing local pure qubits; the proof's catalysis argument is asymptotic. The +k is the ancillas' own information, so this is ∆∞(τ) = ∆∞(ρ)
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Theorem 4, p. 24

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_f4.hex_ac.Def_LocalInfoDeficit_TensorPower

open Matrix Filter Topology

namespace LocalInfoDeficit

/-- **Theorem 4** (arXiv:quant-ph/0410090v1, Theorem 4, p. 24; Section IV, p. 8, and IV E, p. 10). Local pure
ancillas do not help in the process of distilling local information.

Read with the regularized localisable information (14): for any party `X` and any `k`, adding `k`
pure qubits `|0⟩` per copy at party `X` (`τ = ρ ⊗ |0…0⟩⟨0…0|`) raises `Il∞` by exactly the `k`
bits of the ancillas themselves. Both limits `Il∞(ρ) = lim_n Il(ρ^{⊗n})/n` and `Il∞(τ)` exist, and
`Il∞(τ) = Il∞(ρ) + k`; equivalently the regularized deficit is unchanged, `∆∞(τ) = ∆∞(ρ)`.
Any finite set of parties and any subsystem dimensions. -/
theorem theorem_4 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (X : P) (k : ℕ) :
    ∃ L L' : ℝ,
      Tendsto (fun n : ℕ => localisable (tpowOwn own n) (tpow ρ n) / n) atTop (𝓝 L) ∧
      Tendsto (fun n : ℕ =>
        localisable (tpowOwn (ancOwn own X k) n) (tpow (withAnc ρ k) n) / n) atTop (𝓝 L') ∧
      L' = L + k := by sorry

end LocalInfoDeficit
