-- Prove2me | Theorems.hex_16.hex_3f.Thm_BipartiteQS_KeyBound_gamma_state_bound
-- name    : BipartiteQS.KeyBound.gamma_state_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:48.548593+00:00
-- url     : https://prove2.me/theorems/163fd201-6908-5790-85b4-e09766934f6a
-- title:
--   Gamma-state bound (in the proof of Proposition 4.19) — every private gamma state of length $m$ has $E_{sq}(\gamma_m)\ge m$
-- statement:
--   Let $m\ge0$ and let $\gamma_m$ be a private gamma state of length $m$ (Definition 3.2, p. 97): key systems $A$, $B$ of dimension $2^m$, shields $A'$, $B'$ of arbitrary finite dimensions, and
--   $$\gamma_m=U\big(|\psi\rangle\langle\psi|_{AB}\otimes\rho_{A'B'}\big)U^\dagger,\qquad |\psi\rangle=\tfrac1{\sqrt{2^m}}\textstyle\sum_i|i\rangle|i\rangle,\qquad U=\sum_{ij}|ij\rangle\langle ij|\otimes U^{A'B'}_{ij},$$
--   for a state $\rho_{A'B'}$ and unitaries $U_{ij}$. Then the squashed entanglement of $\gamma_m$ across the cut $AA'\,|\,BB'$ satisfies
--   $$E_{sq}(\gamma_m)\ge m,$$
--   where $E_{sq}(\rho_{XY})=\inf\{\tfrac12I(X;Y|E)_\omega:\ \omega_{XYE}\text{ a state},\ \operatorname{Tr}_E\omega=\rho\}$ (Definition 4.1, entropies in bits, $E$ of any finite dimension).
--
--   **Formalization Note** The key is indexed by `Fin (2^m)`, the shields by `Fin sa`, `Fin sb`; Alice holds (key, shield) and Bob holds (key, shield). Gamma states are the published `AntisymEnt.IsPrivateState` and $E_{sq}$ the published `AntisymEnt.squashedEnt`, valued in $[0,\infty]$; the conclusion is `(m : ℝ≥0∞) ≤ squashedEnt γ`.
--
--   Differences from the source:
--   - reading: the proof writes the gamma state with |ψ⟩ = (1/√m) Σ_{i=1}^m |i⟩|i⟩ (key dimension m, p. 142) → key dimension 2^m and |ψ⟩ = 2^{-m/2} Σ_i |ii⟩, as in Definition 3.2 (p. 97, PDF 124, page image); reason: γ_m is defined in Definition 3.2 with dimension 2^m, and with key dimension m the bound fails (m = 2, trivial shields: E_sq of a maximally entangled state of dimension 2 is 1 < 2)
--   - encoding: controlled twisting U = Σ_{ij} |ij⟩⟨ij| ⊗ U_ij → unitaries U_i on the diagonal blocks only (published IsPrivateState); reason: |ψ⟩ ⊗ ρ is supported on span{|ii⟩}, where only U_ii acts, so both describe the same set of states
--   - encoding: real-valued E_sq → value in [0, ∞] with ½ I(A;B|E) entered through ENNReal.ofReal; reason: I(A;B|E) ≥ 0 on states, so the infimum is the same number
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Gamma-state bound E_sq(gamma_m) >= m (in the proof of Prop. 4.19), p. 143

import Mathlib
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_2c.hex_86.Def_AntisymEnt_Operational

open scoped ENNReal

namespace BipartiteQS.KeyBound

/-- **Gamma-state bound** (Christandl, *The Structure of Bipartite Quantum States*, PhD thesis,
2006, arXiv:quant-ph/0604183v1, in the proof of Proposition 4.19, pp. 142–143, PDF 169–170):
"This shows that `E_sq(γ_m) ≥ m`."

For every private gamma state `γ_m` of length `m` (Definition 3.2, p. 97: key systems `A`, `B`
of dimension `2^m`, shields `A'`, `B'` of any finite dimensions `sa`, `sb`,
`γ = U (|ψ⟩⟨ψ|_{AB} ⊗ ρ_{A'B'}) U†` with `|ψ⟩ = 2^{-m/2} Σ_i |ii⟩` and a controlled twisting
`U = Σ_{ij} |ij⟩⟨ij| ⊗ U_{ij}`; the published `AntisymEnt.IsPrivateState`), the squashed
entanglement across the cut `AA' | BB'` (published `AntisymEnt.squashedEnt`, bits, all finite
extensions) is at least `m`. -/
theorem gamma_state_bound {m sa sb : ℕ}
    (γ : Matrix ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb))
      ((Fin (2 ^ m) × Fin sa) × (Fin (2 ^ m) × Fin sb)) ℂ)
    (hγ : AntisymEnt.IsPrivateState γ) :
    (m : ℝ≥0∞) ≤ AntisymEnt.squashedEnt γ := by sorry

end BipartiteQS.KeyBound
