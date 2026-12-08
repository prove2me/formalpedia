-- Prove2me | Theorems.hex_31.hex_00.Thm_TriangleMagic_theorem_2
-- name    : TriangleMagic.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:17.79917+00:00
-- url     : https://prove2.me/theorems/31004235-4054-5f97-8e6a-8e6214d0f204
-- title:
--   Theorem 2 (Magic Distillation): a state is non-deterministically convertible to single-qubit magic by stabilizer operations iff the Triangle Criterion detects it
-- statement:
--   **Theorem 2 (Magic Distillation).** Let $n\ge1$ and let $\rho$ be an $n$-qubit density matrix. Then $\rho$ can be non-deterministically transformed into a single-qubit magic state by a stabilizer protocol with post-selection — stabilizer ancillas, Clifford unitaries, Pauli measurements with post-selection (and discarding of qubits), in any finite sequence, ending with a nonzero single-qubit output whose normalization lies outside $\mathrm{STAB}_1$ — if and only if $\rho$ is detected by the Triangle Criterion: there are three pure stabilizer states with $\mathrm{Tr}(\psi_i\psi_j)=1/2$ ($i\ne j$) and $\mathrm{Tr}(\rho\psi_1)>\mathrm{Tr}(\rho\psi_2)+\mathrm{Tr}(\rho\psi_3)$.
--
--   Differences from the source:
--   - reading: the operations "Clifford unitary rotations, Pauli measurements with post-selection, and stabilizer ancillas" → a finite sequence of steps: append an ancilla $\sigma\in\mathrm{STAB}_k$ (mixed allowed), a Clifford unitary on all qubits, a post-selected measurement of a Hermitian Pauli, or discarding the last $k$ qubits; reason: the output is a single qubit, so discarding is implicit in the paper; discarding is a mixture of post-selected Pauli-$Z$ branches and a mixed stabilizer ancilla is a mixture of pure ones, and $\mathrm{STAB}_1$ is convex, so a magic mixture forces a magic branch: these additions change no instance
--   - reading: "non-deterministically transformed into a single-qubit magic state" → some protocol maps $\rho$ to a single-qubit operator $\tau\ne0$ with $\tau/\mathrm{Tr}\,\tau\notin\mathrm{STAB}_1$; reason: a post-selected branch has nonzero probability exactly when its unnormalized output is nonzero; magic = outside the stabilizer polytope (p. 2)
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 2, p. 3

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion
import Definitions.hex_76.hex_74.Def_TriangleMagic_Protocol

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 2 (Magic Distillation)** (arXiv:2512.16777v2, p. 3). An `n`-qubit state `ρ` can be
non-deterministically transformed into a single-qubit magic state with Clifford unitary rotations,
Pauli measurements with post-selection and stabilizer ancillas (and discarding of qubits) if and
only if it is detected by the Triangle Criterion. -/
theorem theorem_2 {n : ℕ} (hn : 1 ≤ n) (ρ : Mat n) (hρ : IsDensity ρ) :
    Convertible ρ ↔ TriangleDetected ρ := by sorry

end TriangleMagic
