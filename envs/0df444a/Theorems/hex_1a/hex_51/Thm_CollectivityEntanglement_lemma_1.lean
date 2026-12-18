-- Prove2me | Theorems.hex_1a.hex_51.Thm_CollectivityEntanglement_lemma_1
-- name    : CollectivityEntanglement.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:19:32.213378+00:00
-- url     : https://prove2.me/theorems/1a518dd9-22ee-5ab4-8740-1f1483bd578d
-- title:
--   Lemma 1 — centered two-site expectation: |⟨ψ|T|ψ⟩| ≤ 2‖T‖(√p_{ij} + √(p_ip_j))
-- statement:
--   Let T = T† be supported on two distinct sites i, j with P_iTP_i = P_jTP_j = 0. For normalized |ψ⟩, p_k := ⟨ψ|Q_k|ψ⟩ (k ∈ {i,j}), p_{i,j} := ⟨ψ|Q_iQ_j|ψ⟩. Then |⟨ψ|T|ψ⟩| ≤ 2‖T‖(√p_{i,j} + √(p_ip_j)).
--
--   Differences from the source:
--   - generalization: P_i, Q_i built from the reference vectors |0⟩_i of Eq. (S.17) (top eigenvectors of the ground state’s one-site reduced states) → arbitrary unit reference vectors; no ground-state hypothesis; reason: the proof uses only that the P_i are rank-one projections (Eqs. (S.46)-(S.47) and the joint occupation basis); the paper’s choice is an instance
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 1, p. 7 (PDF 22)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 1 (Supplementary p. 7, PDF 22). Let `T = T†` be supported on two distinct sites `i, j` with
`P_i T P_i = P_j T P_j = 0`. For a normalized `|ψ⟩`, with `p_k := ⟨ψ|Q_k|ψ⟩` (`k ∈ {i, j}`) and
`p_{i,j} := ⟨ψ|Q_iQ_j|ψ⟩`: `|⟨ψ|T|ψ⟩| ≤ 2‖T‖(√p_{i,j} + √(p_i p_j))`. -/
theorem lemma_1 {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (e : RefVecs dims)
    (he : e.IsUnit) (i j : ι) (hij : i ≠ j) (T : Op dims) (hT : T.IsHermitian)
    (hsupp : IsSupportedOn T {i, j}) (hPi : Pproj e i * T * Pproj e i = 0)
    (hPj : Pproj e j * T * Pproj e j = 0) (ψ : Vec dims) (hψ : vnorm ψ = 1) :
    ‖expect T ψ‖ ≤ 2 * opNorm T * (Real.sqrt (expect (Qproj e i * Qproj e j) ψ).re +
      Real.sqrt ((expect (Qproj e i) ψ).re * (expect (Qproj e j) ψ).re)) := by sorry

end CollectivityEntanglement
