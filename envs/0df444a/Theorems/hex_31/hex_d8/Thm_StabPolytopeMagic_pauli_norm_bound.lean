-- Prove2me | Theorems.hex_31.hex_d8.Thm_StabPolytopeMagic_pauli_norm_bound
-- name    : StabPolytopeMagic.pauli_norm_bound
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:37.641306+00:00
-- url     : https://prove2.me/theorems/31d83aa0-0814-559e-8b48-d9e391898462
-- title:
--   Pauli-norm bound on $\mathrm{STAB}_n$ (Sec. V) — a pure stabilizer state has exactly $d$ unit Pauli expectations, and $\mathcal D\le1$ on $\mathrm{STAB}_n$
-- statement:
--   Let $n\ge1$, $d=2^n$. Every pure stabilizer state $|\phi\rangle$ has exactly $d$ nonzero Pauli expectation values $\mathrm{Tr}(P|\phi\rangle\langle\phi|)$, $P\in\{I,X,Y,Z\}^{\otimes n}$, each of unit magnitude. By convexity, $\mathcal D(\rho)\le1$ for every $\rho\in\mathrm{STAB}_n$, so $\mathcal D(\rho)>1$ certifies magic.
--
--   Differences from the source:
--   - encoding: "by convexity, D(ρ) ≤ 1 … so D(ρ) > 1 certifies magic" → the two stated facts: the count and modulus of the Pauli expectations of pure stabilizer states, and D(ρ) ≤ 1 on STAB_n; reason: "D(ρ) > 1 certifies magic" is the contrapositive of D ≤ 1 on STAB_n
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Pauli-norm bound on STAB_n (Sec. V), p. 4

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Pauli-norm bound on `STAB_n` (Sec. V), arXiv:2609.03944v3, p. 4. Every pure stabilizer state has
exactly `d` nonzero Pauli expectation values, each of unit magnitude; by convexity `D(ρ) ≤ 1` for
every `ρ ∈ STAB_n`, so `D(ρ) > 1` certifies magic. -/
theorem pauli_norm_bound (n : ℕ) (hn : 1 ≤ n) :
    (∀ ψ : EuclideanSpace ℂ (QAlgorithms.Qubits n), QAlgorithms.IsStabilizerState ψ →
      (Finset.univ.filter fun σ : Fin n → PauliLabel =>
          trace (pauli σ * QAlgorithms.pureDensity ψ) ≠ 0).card = 2 ^ n ∧
      ∀ σ : Fin n → PauliLabel, trace (pauli σ * QAlgorithms.pureDensity ψ) ≠ 0 →
        ‖trace (pauli σ * QAlgorithms.pureDensity ψ)‖ = 1) ∧
    ∀ ρ ∈ STAB n, paulinorm n ρ ≤ 1 := by sorry

end StabPolytopeMagic
