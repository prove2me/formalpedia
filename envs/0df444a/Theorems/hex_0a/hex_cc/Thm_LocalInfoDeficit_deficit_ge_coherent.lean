-- Prove2me | Theorems.hex_0a.hex_cc.Thm_LocalInfoDeficit_deficit_ge_coherent
-- name    : LocalInfoDeficit.deficit_ge_coherent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:45.50549+00:00
-- url     : https://prove2.me/theorems/0acca401-5eb1-5408-a476-a1bf77b3c0d3
-- title:
--   Eqs. (45)-(46) — $\Delta(\rho)\ge S(\rho_X)-S(\rho)$, equivalently $I_l(\rho)\le N-S(\rho_X)$ (corrected: $I$ in (46) is $I_l$)
-- statement:
--   For every state $\rho$ and every party $X$, the quantum deficit is no smaller than the coherent information:
--
--   $$
--   \Delta(\rho)\ge S(\rho_X)-S(\rho),\qquad\text{equivalently}\qquad I_l(\rho)\le N-S(\rho_X),
--   $$
--
--   with $N=\log_2D$.
--
--   Differences from the source:
--   - correction: (46) I(ρ) ≤ N − S(ρ_X) → I_l(ρ) ≤ N − S(ρ_X); reason: (46) is introduced by 'or' as a restatement of (45), and by Definition 4 (∆ = I − I_l, I = N − S) (45) is exactly I_l ≤ N − S(ρ_X); the printed I(ρ) ≤ N − S(ρ_X) says S(ρ) ≥ S(ρ_X), false for every pure entangled state (e.g. a Bell state: S(ρ) = 0, S(ρ_A) = 1)
--   - generalization: X = A, B, C, …, qubits → any party of any finite configuration with subsystems of any dimensions; reason: Section VII states the bullet for bipartite and multipartite states; the printed parties are instances
--   - encoding: N, the number of qubits → log₂ D; reason: equal for qubits
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VII, eqs. (45)-(46), p. 17

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit

open Matrix

namespace LocalInfoDeficit

/-- **Eqs. (45)-(46)** (arXiv:quant-ph/0410090v1, Section VII, p. 17). The quantum deficit is no smaller than the
coherent information: `∆(ρ) ≥ S(ρ_X) − S(ρ)` (45) for every party `X`, or equivalently
`Il(ρ) ≤ N − S(ρ_X)` ((46) with `Il` in place of the printed `I`), `N = log₂ D`. Any finite set of
parties (the paper: `X = A, B, C, …`). -/
theorem deficit_ge_coherent {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (X : P) :
    QAlgorithms.vnEntropy (redState own X ρ) - QAlgorithms.vnEntropy ρ ≤ deficit own ρ ∧
      localisable own ρ ≤
        Real.logb 2 (Fintype.card (Sp d)) - QAlgorithms.vnEntropy (redState own X ρ) := by sorry

end LocalInfoDeficit
