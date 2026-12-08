-- Prove2me | Theorems.hex_22.hex_ff.Thm_LocalInfoDeficit_pure_state_deficit
-- name    : LocalInfoDeficit.pure_state_deficit
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:35.160378+00:00
-- url     : https://prove2.me/theorems/22ff5343-3728-5267-be2d-3b5de7e74f79
-- title:
--   Section VII — for pure bipartite states $\Delta(\psi)=\Delta_{\rm sep}(\psi)=S(\rho_A)$ (corrected: "no greater" in the argument reads "no smaller")
-- statement:
--   For every pure state $\psi$ shared by two parties $A$ and $B$, the deficit equals the entanglement and so does the thermodynamical cost of erasing entanglement:
--
--   $$
--   \Delta(\psi)=S(\rho_A),\qquad\Delta_{\rm sep}(\psi)=S(\rho_A),
--   $$
--
--   where $\rho_A$ is $A$'s reduced state. The subsystems may be split between the two parties in any way, with any dimensions.
--
--   Differences from the source:
--   - correction: 'from the theorem we have that deficit is no greater than entanglement' → the stated equality (the theorem gives ∆ ≥ E_r = S(ρ_A)); reason: Theorem 3 is a lower bound; the next sentences give the upper bound by a protocol, so 'no greater' must read 'no smaller'. The claimed equality is unaffected
--   - generalization: C^d ⊗ C^d ('2 log d') → two parties holding any elementary subsystems of any dimensions; reason: the protocol and Theorem 3 do not use equal dimensions; d ⊗ d is an instance
--   - encoding: ∆sep real → ∆sep in EReal; reason: Lean convention; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VII, pure bipartite states, p. 18

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_c7.hex_99.Def_LocalInfoDeficit_ErasureCost

open Matrix

namespace LocalInfoDeficit

/-- **Pure bipartite states** (arXiv:quant-ph/0410090v1, Section VII, p. 18). For a pure bipartite state `ψ` the
deficit equals the entanglement: `∆(ψ) = S(ρ_A)`; and the thermodynamical cost of erasing
entanglement of pure states equals their entanglement: `∆sep(ψ) = S(ρ_A)`.

Two parties `0` (Alice) and `1` (Bob), any elementary subsystems of any dimensions and any
allocation; `ψ` is a unit vector and `ρ_A` Alice's reduced state. -/
theorem pure_state_deficit {J : Type} [Fintype J] [DecidableEq J] (d : J → ℕ) (own : J → Fin 2)
    (ψ : Sp d → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    deficit own (pureDens ψ) = QAlgorithms.vnEntropy (redState own 0 (pureDens ψ)) ∧
      erasureCost own (pureDens ψ) =
        ((QAlgorithms.vnEntropy (redState own 0 (pureDens ψ)) : ℝ) : EReal) := by sorry

end LocalInfoDeficit
