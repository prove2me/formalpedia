-- Prove2me | Theorems.hex_16.hex_13.Thm_LocalInfoDeficit_theorem_2
-- name    : LocalInfoDeficit.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:55.751327+00:00
-- url     : https://prove2.me/theorems/161315a7-6a82-5ccc-92eb-ad90df691c48
-- title:
--   Theorem 2 — $\Delta(\rho)\ge E_r(\rho)$
-- statement:
--   For every state $\rho$ of a finite-dimensional system distributed among the parties, the quantum deficit is bounded from below by the relative entropy of entanglement:
--
--   $$
--   \Delta(\rho)\ge E_r(\rho).
--   $$
--
--   Here $E_r$ is the base-2 relative entropy distance to the states that are fully separable with respect to the allocation.
--
--   Differences from the source:
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: relative entropy S(ρ|σ) = trρ log ρ − trρ log σ, possibly infinite → published base-2 `qRelEntropy`, +∞ when supp ρ ⊄ supp σ, values and infima in EReal; reason: Lean convention for the extended value; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Theorem 2, p. 15

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Theorem 2** (arXiv:quant-ph/0410090v1, Theorem 2, p. 15; multipartite by Section VI E, p. 17). For every state
`ρ` the quantum deficit is bounded from below by the relative entropy of entanglement:
`∆(ρ) ≥ Er(ρ)` (31).

The configuration is arbitrary: any finite set of parties `P` (the printed case is `P = {A, B}`),
any finite set of elementary subsystems `J` of any dimensions `d`, and any allocation `own`. `Er` is
the base-2 relative entropy distance to the states fully separable w.r.t. `own` (in `EReal`), and
`∆ = I − Il` with `Il` the supremum over CLOCC protocols (Definitions 3-4). -/
theorem theorem_2 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    relEntEnt own ρ ≤ (deficit own ρ : EReal) := by sorry

end LocalInfoDeficit
