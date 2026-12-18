-- Prove2me | Theorems.hex_2b.hex_34.Thm_DCPSim_proposition_1
-- name    : DCPSim.proposition_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:23.875478+00:00
-- url     : https://prove2.me/theorems/2b34bcea-e80a-5225-ab98-a99f9a4af5d7
-- title:
--   Proposition 1 — 3PP states are exactly the states prepared from $|0\rangle,|+\rangle$ by Pauli, CNOT and $T$ gates
-- statement:
--   A state $\psi$ (unit vector) is a 3PP state if and only if, up to global phase, it can be prepared from $|0\rangle$ and $|+\rangle$ states by a circuit of Pauli, CNOT and $T$ gates: $\psi=e^{i\theta}U_m\cdots U_1\bigotimes_{i\in P}|+\rangle\bigotimes_{i\notin P}|0\rangle$ for a set $P$ of qubits and gates $U_\ell\in\{X_j,Y_j,Z_j,\mathrm{CNOT}_{c\to t},T_j\}$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - encoding: a state (unit vector); 'up to global phase' → IsUnitVec ψ (Euclidean norm 1); equality up to a factor e^{iθ}, θ ∈ ℝ, or a scalar λ with |λ| = 1; reason: the paper's standing convention (pp. 4-5, 12); same instances
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Proposition 1, p. 5

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_65.hex_5c.Def_DCPSim_State3PP

namespace DCPSim

/-- arXiv:2610.06811v1, Proposition 1, p. 5 (preparation of 3PP states). A state is a 3PP state
iff, up to global phase, it can be prepared from `|0⟩` and `|+⟩` states by a circuit of Pauli,
CNOT and `T` gates. -/
theorem proposition_1 {n : ℕ} (ψ : Bits n → ℂ) (hψ : IsUnitVec ψ) :
    Is3PP ψ ↔ ∃ (P : Finset (Fin n)) (gs : List (PCTGate n)) (θ : ℝ),
      ψ = Complex.exp (θ * Complex.I) • (circuitMat PCTGate.mat gs).mulVec (plusZeroState P) := by sorry

end DCPSim
