-- Prove2me | Theorems.hex_05.hex_c8.Thm_SparseHamSim_theorem_3
-- name    : SparseHamSim.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:04.439455+00:00
-- url     : https://prove2.me/theorems/05c8bef3-be2f-53a8-8f51-0f100438020b
-- title:
--   Theorem 3 — simulating a 2-sparse $H$ for $\tau=\pi N/2$ to precision $1/4$ needs $\ge\tau/2\pi$ queries
-- statement:
--   For every positive integer $N$, consider the Hamiltonians $H_X$, $X\in\{0,1\}^N$, of the proof (on the $2(N+1)$ states $|k,j\rangle$). Each $H_X$ is Hermitian, 2-sparse with Problem 2 black box $f_X$ (computable from $X$ by reading one bit per answer), and $\|H_X\|=N/2$, so evolving for $t=\pi$ is scaled time $\tau=\pi N/2$. Every quantum query algorithm, with any finite workspace, that for every $X$ outputs a state whose system register is within trace distance $1/4$ of $e^{-i\pi H_X}|0,0\rangle$ makes at least $\tau/2\pi$ queries to the oracle of $H_X$.
--
--   (Paper: For all positive integers $N$ there exists a row-computable 2-sparse Hamiltonian $H$ such that simulating the evolution of $H$ for scaled time $\tau=\pi N/2$ within precision $1/4$ requires at least $\tau/2\pi$ queries to $H$.)
--
--   Differences from the source:
--   - reading: 'there exists a row-computable 2-sparse Hamiltonian H such that simulating H … requires at least τ/2π queries to H' → the explicit family H_X (X ∈ {0,1}^N) of the proof, accessed through its oracle; an algorithm must succeed for every X; reason: for a single known H the claim is empty (an algorithm can hard-code H and use no query); the proof's content (pp. 4–5) is the lower bound for the family through the parity of X
--   - reading: 'queries to H' (the Problem 2 black box f of H, p. 2) → the reversible oracle |x,i,z⟩ ↦ |x,i,z ⊕ y_X(x,i)⟩ (and its inverse) on the neighbour position y_X(x,i) = (f_X(x,i)).1, with the fixed neighbour order of HardFamily; reason: the entry (f_X(x,i)).2 = H_X(x,y) is a fixed X-independent function of (x, y), so this oracle and the full f_X oracle simulate each other without queries; the order puts absent neighbours last as Problem 2 requires
--   - generalization: an algorithm simulating the evolution e^{−iπH_X} within precision 1/4 → any algorithm (arbitrary X-independent start state, any finite workspace) whose system register ends within trace distance 1/4 of e^{−iπH_X}|0,0⟩ for every X; reason: a simulation of e^{−iπH_X} with maximum error ≤ 1/4 is in particular such an algorithm (input |0,0⟩), so the lower bound for the larger class gives the paper's
--   - encoding: τ = πN/2 (scaled time ‖H‖t) → t = π, with ‖H_X‖ = N/2 as a clause of the conclusion; the threshold written (π·N/2)/(2π); reason: τ = ‖H_X‖·π = πN/2 as in the proof (p. 5); same quantity
-- source:
--   Berry, Ahokas, Cleve, Sanders, Efficient quantum algorithms for simulating sparse Hamiltonians, arXiv:quant-ph/0508139v2, Theorem 3, p. 4

import Mathlib
import Definitions.hex_1e.hex_7e.Def_SparseHamSim_HardFamily

namespace SparseHamSim

open Matrix

/-- **Theorem 3** (arXiv:quant-ph/0508139v2, Theorem 3, p. 4), for the family `H_X` of its proof.
For every positive integer `N`, the Hamiltonians `H_X` (`X ∈ {0,1}^N`) on the `2(N+1)`-dimensional
space spanned by `|k, j⟩` are Hermitian, 2-sparse with Problem 2 black box `f_X` (each answer of
which reads one bit of `X`), and have `‖H_X‖ = N/2`, so evolving for `t = π` is scaled time
`τ = ‖H_X‖π = πN/2`. Every quantum query algorithm (with any finite workspace) that, for every
`X`, outputs a state whose system register is within trace distance `1/4` of
`e^{−iπH_X}|0, 0⟩` makes at least `τ/2π` queries to the oracle of `H_X`. -/
theorem theorem_3 (N : ℕ) (hN : 0 < N) :
    (∀ X : Fin N → Bool, (hX N X).IsHermitian ∧ IsSparseOracle (hX N X) 2 (fX N X) ∧
        opNorm (hX N X) = (N : ℝ) / 2) ∧
    ∀ (W : Type) [Fintype W] [DecidableEq W] (A : QueryAlg N W),
      (∀ X : Fin N → Bool,
        traceDist (reducedSys (A.finalState X)) (pureState (evol (hX N X) Real.pi *ᵥ e00 N)) ≤
          1 / 4) →
      (Real.pi * N / 2) / (2 * Real.pi) ≤ (A.numQueries : ℝ) := by sorry

end SparseHamSim
