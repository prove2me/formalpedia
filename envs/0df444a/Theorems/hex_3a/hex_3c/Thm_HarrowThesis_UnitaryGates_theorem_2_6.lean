-- Prove2me | Theorems.hex_3a.hex_3c.Thm_HarrowThesis_UnitaryGates_theorem_2_6
-- name    : HarrowThesis.UnitaryGates.theorem_2_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:41:52.966482+00:00
-- url     : https://prove2.me/theorems/3a3cfbcb-a3b5-5c1c-a857-f6b01706ac15
-- title:
--   Theorem 2.6 — the entanglement capacity of a bipartite unitary equals its largest one-use entanglement increase, $E(U)=\Delta E_U$
-- statement:
--   For a bipartite unitary $U$ on $\mathcal H_A\otimes\mathcal H_B$, the entanglement capacity $E(U)$ — the largest $E$ with $\langle U\rangle\ge E[qq]$ in the sense of Definition 1.16 (Eq. (2.6)) — equals $$\Delta E_U:=\sup_{|\psi\rangle\in\mathcal H_{AA'BB'}}E((U_{AB}\otimes I_{A'B'})|\psi\rangle)-E(|\psi\rangle)\qquad(2.8),$$ the supremum ranging over ancilla Hilbert spaces $A',B'$ of any finite dimension and over all pure states $|\psi\rangle$, where $E(|\psi\rangle)=H(AA')_\psi$ is the entropy of entanglement in bits. Both sides are taken in the extended reals.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A, H_B with orthonormal bases; operators and vectors on H_A ⊗ H_B → finite types A, B; vectors A × B → ℂ, matrices indexed by A × B, Kronecker products; reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite X; same instances
--   - encoding: Hilbert spaces H_A, H_B (dimension ≥ 1) → [Nonempty A] [Nonempty B]; reason: a Hilbert space carrying a state has dimension ≥ 1; excludes only the zero space, where no state exists
--   - generalization: U ∈ U_{d×d}, a gate on ℂ^d ⊗ ℂ^d ("the generalization to d_A × d_B is straightforward", p. 56) → a unitary on ℂ^A ⊗ ℂ^B for arbitrary finite nonempty A, B (d_A × d_B); reason: the book announces this generalization; A = B = Fin d gives the printed statement
--   - reading: ⟨U⟩ ≥ β in the sense of Definitions 1.16 and 1.18 → AsymRes.Ge of the Chapter 1 draft, duplicated here: integer k ≥ 1; a protocol on any rearrangement of the depth-ℓ list; η-validity required for every input state extending the test state; ⟨U⟩ = (U^{⊗n})_n without test state; reason: same readings as the Chapter 1 mission (recorded there); duplicated because drafts cannot import drafts
--   - reading: E(U) = "the largest E such that ⟨U⟩ ≥ E[qq]" (Eq. (2.6)) → supremum in EReal of {0} ∪ {E > 0 : ⟨U⟩ ≥ E[qq]}; reason: the maximum exists (the region is closed, p. 61) and equals the supremum; E = 0 (generate nothing) is always achievable and zα is defined for z > 0 only (Definition 1.20); EReal has no junk value on unbounded sets
--   - encoding: ancilla Hilbert spaces A′, B′ of any finite dimension; |ψ⟩ ∈ H_{AA′BB′} → A′ = Fin kA, B′ = Fin kB for all kA, kB ∈ ℕ; unit vectors ψ : (A × Fin kA) × (B × Fin kB) → ℂ; ΔE_U as an EReal supremum; reason: every finite-dimensional ancilla is ℂ^k for some k (kA = 0 or kB = 0 admit no unit vector and add nothing); EReal avoids a junk value
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 2.6, p. 57

import Mathlib
import Definitions.hex_28.hex_25.Def_HarrowThesis_UnitaryGates_Capacities

open scoped Matrix ComplexOrder ComplexConjugate Kronecker

namespace HarrowThesis.UnitaryGates

/-- **Theorem 2.6**, Harrow, arXiv:quant-ph/0512255v1, p. 57. For a bipartite unitary `U` on
`H_A ⊗ H_B`, the entanglement capacity `E(U)` (the largest `E` with `⟨U⟩ ≥ E[qq]`, Eq. (2.6))
equals
`ΔE_U := sup_{|ψ⟩ ∈ H_{AA′BB′}} E((U_{AB} ⊗ I_{A′B′})|ψ⟩) − E(|ψ⟩)` (2.8),
where the supremum ranges over ancilla Hilbert spaces `A′`, `B′` of any finite dimension and
over all pure states `|ψ⟩`, and `E` is the entropy of entanglement in bits. -/
theorem theorem_2_6 {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (U : Matrix (A × B) (A × B) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    entCap U = deltaE U := by sorry

end HarrowThesis.UnitaryGates
