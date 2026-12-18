-- Prove2me | Theorems.hex_21.hex_51.Thm_DCPSim_theorem_A_3
-- name    : DCPSim.theorem_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:00:07.086695+00:00
-- url     : https://prove2.me/theorems/2151ffe7-ce8a-5c70-8526-02e746479656
-- title:
--   Theorem A.3 — phase functions of diagonal Clifford operators are the Clifford phase polynomials
-- statement:
--   A function $d:\mathbb F_2^n\to\mathbb Z_8$ is the phase function of a diagonal Clifford operator up to global phase (there are a diagonal unitary $U$ normalizing the Pauli group and $\theta\in\mathbb R$ with $U|x\rangle=e^{i\theta}\omega_8^{d(x)}|x\rangle$) if and only if it has the form (A.7) $d(x)=d_0+2\sum_i\alpha_ix_i+4\sum_{i<j}\beta_{ij}x_ix_j\pmod 8$; and (A.7) is equivalent to (A.8) $d(x)=d_0+2\sum_{u\ne0}b_u\langle u,x\rangle\pmod 8$, where $d_0\in\mathbb Z_8$, $\alpha_i,b_u\in\mathbb Z_4$, $\beta_{ij}\in\mathbb F_2$.
--
--   Differences from the source:
--   - encoding: F_2^n, vectors of C^{2^n}, qubits 1, …, n → Bits n = Fin n → ZMod 2, vectors Bits n → ℂ (computational-basis amplitudes), qubits Fin n (from 0); reason: Lean convention; the same objects and instances
--   - reading: 'diagonal Clifford operator' → a diagonal unitary U with UPU† in the Pauli group {i^cX(a)Z(b)} for every Pauli P; reason: the standard definition of the Clifford group as the normalizer of the Pauli group, restricted to diagonal unitaries
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Theorem A.3, p. 25

import Mathlib
import Definitions.hex_0e.hex_03.Def_DCPSim_PhasePoly
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups

namespace DCPSim

/-- arXiv:2610.06811v1, Theorem A.3, p. 25 (Clifford phase polynomials). A function
`d : 𝔽₂ⁿ → ℤ₈` is the phase function of a diagonal Clifford operator up to global phase
(`U|x⟩ = e^{iθ} ω₈^{d(x)}|x⟩`) iff it has the form (A.7)
`d(x) = d₀ + 2∑ αᵢxᵢ + 4∑_{i<j} β_{ij}xᵢxⱼ (mod 8)`, and (A.7) is equivalent to (A.8)
`d(x) = d₀ + 2∑_{u ≠ 0} b_u⟨u, x⟩ (mod 8)` (`d₀ ∈ ℤ₈`, `αᵢ, b_u ∈ ℤ₄`, `β_{ij} ∈ 𝔽₂`). -/
theorem theorem_A_3 {n : ℕ} (d : Bits n → ZMod 8) :
    ((∃ U : Mat n, IsDiagClifford U ∧ ∃ θ : ℝ, ∀ x, U x x = Complex.exp (θ * Complex.I) * w8 (d x))
      ↔ IsCliffordPP d) ∧
    (IsCliffordPP d ↔ IsCliffordParityForm d) := by sorry

end DCPSim
