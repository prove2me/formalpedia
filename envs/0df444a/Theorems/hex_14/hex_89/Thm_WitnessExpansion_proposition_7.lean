-- Prove2me | Theorems.hex_14.hex_89.Thm_WitnessExpansion_proposition_7
-- name    : WitnessExpansion.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:07.655485+00:00
-- url     : https://prove2.me/theorems/1489b611-8d71-5e77-a15e-27db271f2631
-- title:
--   Proposition 7 — every spectrum occurs in the qudit stabilizer polytope
-- statement:
--   For $q$ an odd prime and every $n$-qudit state $\rho$ there is $\sigma\in\mathrm{STAB}_{n,q}$ with $\mathrm{spec}(\sigma)=\mathrm{spec}(\rho)$ (D11), equivalently $\mathrm{Tr}(\sigma^k)=\mathrm{Tr}(\rho^k)$ for all $k\in\mathbb N$ (D12).
--
--   Differences from the source:
--   - encoding: n-qudit Hilbert space (C^q)^{⊗n}, q an odd prime → basis Fin n → ZMod q with [Fact q.Prime] and q ≠ 2; reason: relabelling of the computational basis
--   - encoding: spec(σ) = spec(ρ) (eigenvalues with multiplicity) → σ.charpoly = ρ.charpoly; reason: equal characteristic polynomials ⇔ equal eigenvalue multisets
-- source:
--   arXiv:2606.27105v1, Proposition 7, p. 34

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion


/-- **Proposition 7** (universality of state spectrum in the stabilizer polytope),
arXiv:2606.27105v1, p. 34. For every `n`-qudit state `ρ` (`q` an odd prime) there is
`σ ∈ STAB_{n,q}` with `spec(σ) = spec(ρ)` (D11) (equal characteristic polynomials, i.e. equal
eigenvalues with multiplicity); equivalently `Tr(σ^k) = Tr(ρ^k)` for all `k ∈ ℕ` (D12). -/
theorem proposition_7 (n q : ℕ) [Fact (Nat.Prime q)] (hq : q ≠ 2) (ρ : Matrix (Qudits n q) (Qudits n q) ℂ)
    (hρ : IsState ρ) :
    ∃ σ ∈ stabQ n q, σ.charpoly = ρ.charpoly ∧ ∀ k : ℕ, (σ ^ k).trace = (ρ ^ k).trace := by sorry

end WitnessExpansion
