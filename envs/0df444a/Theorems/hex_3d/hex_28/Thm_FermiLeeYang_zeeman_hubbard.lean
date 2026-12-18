-- Prove2me | Theorems.hex_3d.hex_28.Thm_FermiLeeYang_zeeman_hubbard
-- name    : FermiLeeYang.zeeman_hubbard
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:18.198799+00:00
-- url     : https://prove2.me/theorems/3d289232-e008-525d-b7df-ca4189227605
-- title:
--   Section 1.2, Eq. (14) — Hubbard model with Zeeman field: after particle-hole on $\downarrow$, $A=\mathrm{diag}(t+h_ZI,-t^T+h_ZI)$, PSD iff $h_Z\ge\|t\|_{\rm op}$
-- statement:
--   Let $S$ be a finite set of sites, $t$ a Hermitian hopping matrix on $S$, $U_i\in\mathbb R$, $h_Z\in\mathbb R$ and $H=\sum_{i,j,\sigma}t_{ij}a^\dagger_{i\sigma}a_{j\sigma}+\sum_i|U_i|(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)+h_Z\sum_i(n_{i\uparrow}-n_{i\downarrow})$ (Eq. (14)). For every Jordan–Wigner ordering: (membership) the particle-hole transformation on all $\downarrow$ modes is implemented by a unitary $\mathcal U$ with $\mathcal U^\dagger H\mathcal U=H_0(A,0)+V+c\,I$, where $A$ is block diagonal with block $t+h_ZI$ on the $\uparrow$ modes and $-t^T+h_ZI$ on the $\downarrow$ modes, $V$ is an interaction of the form (2c) with nonnegative couplings and $c$ is real, and $\mathcal U^\dagger\sum_i(n_{i\uparrow}-n_{i\downarrow})\mathcal U=\sum_{i,\sigma}n_{i\sigma}$ plus a real constant; (PSD) if there is at least one site, this $A$ is positive semidefinite if and only if $h_Z\ge\|t\|_{\rm op}$.
--
--   Differences from the source:
--   - reading: t, the hopping matrix of the Hamiltonian (14) → t Hermitian; reason: a hopping matrix of a Hamiltonian is Hermitian; the eigenvalue argument of p. 5 uses it
--   - reading: 'satisfies the fermionic Lee-Yang condition as long as a sufficiently strong Zeeman field is added' and 'in order to keep A PSD one needs h_Zeeman ≥ ‖t‖op' → membership with the explicit A, V of form (2c) and the field mapped to Σ n plus a constant; and A ⪰ 0 ⟺ ‖t‖op ≤ h_Z; reason: both directions are printed (sufficiency and necessity); Theorem 2 then applies when A ⪰ 0, which the paper does not restate
--   - reading: 'even when the graph is nonbipartite' (a graph) → the iff is stated for a nonempty site set; reason: for an empty site set A is the empty matrix, PSD for every h_Z, while ‖t‖op = 0; a graph has at least one vertex
--   - encoding: |U_i| → U : S → ℝ with |U i| in the Hamiltonian; reason: same set of Hamiltonians
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Repulsive Hubbard model with large magnetic field (Eq. (14)), p. 5

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.2, repulsive Hubbard model with large magnetic field** (Eq. (14)). For the model (14)
on any finite site set with Hermitian hopping `t`, arbitrary `|U_i|` and Zeeman strength `h_Z`, and
every Jordan–Wigner ordering `e`: (membership) the particle-hole transformation on all `↓` modes is
implemented by a unitary `𝒰` with `𝒰†H𝒰 = H₀(A, 0) + V + const`, `A` block diagonal with blocks
`t + h_Z I` (`↑`) and `−tᵀ + h_Z I` (`↓`) and `V` an interaction of the form (2c) with nonnegative
couplings, and `𝒰†(Σ_i (n_{i↑} − n_{i↓}))𝒰 = Σ_{i,σ} n_{iσ}` plus a real constant; (PSD) when there is
at least one site, this `A` is positive semidefinite if and only if `h_Z ≥ ‖t‖_op`
(arXiv:2609.23942v2, Section 1.2, Eq. (14), p. 5). -/
theorem zeeman_hubbard {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S × Fin 2 ≃ Fin N) (t : Matrix S S ℂ) (ht : t.IsHermitian) (U : S → ℝ) (hZ : ℝ) :
    (∃ 𝒰 : Op N, Implements e 𝒰 (particleHole e (fun x => decide (x.2 = 1))) ∧
      ∃ (K : ℕ) (U' : Fin K → ℝ) (r s : Fin K → QOp N) (c c' : ℝ), (∀ k, 0 ≤ U' k) ∧
        𝒰ᴴ * hubbardZeeman e t U hZ * 𝒰 = H0 (zeemanA e t hZ) 0 + Vint U' r s + (c : ℂ) • 1 ∧
        𝒰ᴴ * zeemanField e * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (Nonempty S → ((zeemanA e t hZ).PosSemidef ↔ ImpuritySim.specNorm t ≤ hZ)) := by sorry

end FermiLeeYang
