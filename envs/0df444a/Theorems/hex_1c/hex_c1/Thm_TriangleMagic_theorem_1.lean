-- Prove2me | Theorems.hex_1c.hex_c1.Thm_TriangleMagic_theorem_1
-- name    : TriangleMagic.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:20.911302+00:00
-- url     : https://prove2.me/theorems/1cc1fd45-72d7-5aa2-872c-b4385c0bbe9d
-- title:
--   Theorem 1 (Triangle Criterion): violation of a triangle inequality certifies magic; complete for single-qubit mixed and all pure states
-- statement:
--   **Theorem 1 (Triangle Criterion).**
--   (a) Let $n\ge1$ and $\rho$ an $n$-qubit state. If there are three nearest-neighbour stabilizer pure states $\psi_1,\psi_2,\psi_3$ ($\mathrm{Tr}(\psi_i\psi_j)=1/2$ for $i\ne j$) with $\mathrm{Tr}(\rho\psi_1)>\mathrm{Tr}(\rho\psi_2)+\mathrm{Tr}(\rho\psi_3)$, then $\rho$ is not a mixture of stabilizer states ($\rho\notin\mathrm{STAB}_n$).
--   (b) Every single-qubit (mixed or pure) magic state is detected by the criterion.
--   (c) For every $n\ge1$, every $n$-qubit pure magic state $|\psi\rangle\langle\psi|$ is detected by the criterion.
--
--   Differences from the source:
--   - reading: "This criterion detects all single-qubit mixed magic states and all multi-qubit pure magic states" → (b) every single-qubit density matrix outside $\mathrm{STAB}_1$ is detected; (c) for every $n\ge1$ every unit vector $\psi$ with $|\psi\rangle\langle\psi|\notin\mathrm{STAB}_n$ is detected; reason: "multi-qubit" is read for every qubit number; at $n=1$ clause (c) is a case of (b), so nothing is added
--   - encoding: the traces $\mathrm{Tr}(AB)$ of products of Hermitian operators ($\mathrm{Tr}(\rho\psi)$, $\mathrm{Tr}(\psi_i\psi_j)$, $\mathrm{Tr}\rho^2$, $\mathrm{Tr}(W\rho)$) → their real parts `ovl A B = Re Tr(A B)` (`purity ρ = ovl ρ ρ`); reason: these traces are real, so taking the real part changes no instance
-- source:
--   Liu, Haug, Ye, Liu, Roth, arXiv:2512.16777v2, Theorem 1, p. 2

import Mathlib
import Definitions.hex_8e.hex_8b.Def_TriangleMagic_TriangleCriterion

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

namespace TriangleMagic

/-- **Theorem 1 (Triangle Criterion)** (arXiv:2512.16777v2, p. 2).
(a) An `n`-qubit state violating a triangle inequality `Tr(ρψ₁) > Tr(ρψ₂) + Tr(ρψ₃)` for three
nearest-neighbour stabilizer pure states is not a mixture of stabilizer states;
(b) the criterion detects every single-qubit (mixed) magic state;
(c) it detects every `n`-qubit pure magic state. -/
theorem theorem_1 :
    (∀ (n : ℕ), 1 ≤ n → ∀ ρ : Mat n, IsDensity ρ → TriangleDetected ρ →
        ρ ∉ (STAB : Set (Mat n))) ∧
    (∀ ρ : Mat 1, IsDensity ρ → ρ ∉ (STAB : Set (Mat 1)) → TriangleDetected ρ) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ ψ : Ket n, IsUnitKet ψ → proj ψ ∉ (STAB : Set (Mat n)) →
        TriangleDetected (proj ψ)) := by sorry

end TriangleMagic
