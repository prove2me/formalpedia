-- Prove2me | Theorems.hex_0b.hex_3b.Thm_CollectivityEntanglement_lemma_3
-- name    : CollectivityEntanglement.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:22:02.584827+00:00
-- url     : https://prove2.me/theorems/0b3b19df-531a-5e23-92a1-9e3c95dd7f78
-- title:
--   Lemma 3 — off-diagonal sector estimate ‖Π_{L,z′}ΦΠ_{L,z}‖ ≤ (√z + √z′)√|L| max‖P_iΦQ_i‖
-- statement:
--   For a Hermitian Φ and distinct integers z, z' ∈ {0,…,|L|}: ‖Π_{L,z'}ΦΠ_{L,z}‖ ≤ (√z + √z')√|L| max_{i∈L}‖P_iΦQ_i‖.
--
--   Differences from the source:
--   - generalization: P_i, Q_i built from the reference vectors |0⟩_i of Eq. (S.17) (top eigenvectors of the ground state’s one-site reduced states) → arbitrary unit reference vectors; no ground-state hypothesis; reason: the proof uses only that the P_i are rank-one projections (Eqs. (S.46)-(S.47) and the joint occupation basis); the paper’s choice is an instance
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
--   - encoding: max_{i∈L}‖P_iΦQ_i‖ → any M with ‖P_iΦQ_i‖ ≤ M for all i ∈ L; reason: equivalent (take M the maximum)
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 3, p. 12 (PDF 27)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 3 (Supplementary p. 12, PDF 27). For a Hermitian operator `Φ` and distinct integers
`z, z' ∈ {0, …, |L|}`: `‖Π_{L,z'} Φ Π_{L,z}‖ ≤ (√z + √z')√|L| max_{i∈L} ‖P_i Φ Q_i‖`. The maximum is
encoded by an arbitrary upper bound `M` of the `‖P_iΦQ_i‖`, `i ∈ L`. -/
theorem lemma_3 {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (e : RefVecs dims)
    (he : e.IsUnit) (L : Finset ι) (Φ : Op dims) (hΦ : Φ.IsHermitian) (z z' : ℕ) (hz : z ≤ L.card)
    (hz' : z' ≤ L.card) (hzz : z ≠ z') (M : ℝ)
    (hM : ∀ i ∈ L, opNorm (Pproj e i * Φ * Qproj e i) ≤ M) :
    opNorm (piEq e L z' * Φ * piEq e L z) ≤
      (Real.sqrt z + Real.sqrt z') * Real.sqrt L.card * M := by sorry

end CollectivityEntanglement
