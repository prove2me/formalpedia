-- Prove2me | Theorems.hex_23.hex_7f.Thm_LocalInfoDeficit_theorem_3
-- name    : LocalInfoDeficit.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:59.175792+00:00
-- url     : https://prove2.me/theorems/237f2374-69aa-5425-a073-3ca8ed14e48f
-- title:
--   Theorem 3 — $\Delta_{\rm sep}(\rho)\ge E_r(\rho)$
-- statement:
--   For every state $\rho$, the thermodynamical cost of erasing entanglement is bounded from below by the relative entropy of entanglement:
--
--   $$
--   \Delta_{\rm sep}(\rho)\ge E_r(\rho).
--   $$
--
--   $E_r$ is taken with respect to the initial allocation. $\Delta_{\rm sep}$ is the least entropy production of a CLOCC protocol whose output is separable with respect to its final allocation.
--
--   Differences from the source:
--   - reading: the prose 'the quantum deficit is bounded from below' → ∆sep(ρ) ≥ E_r(ρ); reason: the displayed formula (32), the preceding sentence ('∆sep … is lower bounded by Er, which is the contents of the next theorem') and the proof on p. 16 are all about ∆sep
--   - generalization: bipartite state (Alice and Bob), qubits → any finite set of parties, any finite set of elementary subsystems of any dimensions, any allocation; reason: Section VI E (p. 17) states the result for multipartite states; the printed statement is the instance with two parties and qubit subsystems
--   - encoding: relative entropy S(ρ|σ) = trρ log ρ − trρ log σ, possibly infinite → published base-2 `qRelEntropy`, +∞ when supp ρ ⊄ supp σ, values and infima in EReal; reason: Lean convention for the extended value; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Theorem 3, p. 15

import Mathlib
import Definitions.hex_c7.hex_99.Def_LocalInfoDeficit_ErasureCost
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Theorem 3** (arXiv:quant-ph/0410090v1, Theorem 3, p. 15; multipartite by Section VI E, p. 17). For every state
`ρ` the thermodynamical cost of erasing entanglement is bounded from below by the relative entropy
of entanglement: `∆sep(ρ) ≥ Er(ρ)` (32).

`∆sep` (Definition 6) is the infimum, in `EReal`, of `S(Λρ) − S(ρ)` over the CLOCC protocols `Λ`
whose output is separable w.r.t. the protocol's final allocation; `Er` is taken w.r.t. the initial
allocation `own`. Any finite set of parties and any subsystem dimensions. -/
theorem theorem_3 {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    relEntEnt own ρ ≤ erasureCost own ρ := by sorry

end LocalInfoDeficit
