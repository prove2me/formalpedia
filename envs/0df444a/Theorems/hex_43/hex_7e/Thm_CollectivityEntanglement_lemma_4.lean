-- Prove2me | Theorems.hex_43.hex_7e.Thm_CollectivityEntanglement_lemma_4
-- name    : CollectivityEntanglement.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:21:43.518483+00:00
-- url     : https://prove2.me/theorems/437eb6ed-bfb5-525e-827b-d4b6a87cd226
-- title:
--   Lemma 4 — weighted complement occupation and the r^{−D} pair sum
-- statement:
--   With C_{occ,1} := D^{D/2−α} (0 ≤ α < D/2), (a'_D)^{(2α−D)/(2D)}(2 − 2α/D)^{−1/2} (D/2 ≤ α < D), and C_{occ,2} := √(a_D(1 + log D)): ‖Π_{L^c,≤m0} Σ_{j∈L^c} r_{i,j}^{D−2α} Q_j Π_{L^c,≤m0}‖ ≤ C_{occ,1}^2 F_α(n, m0)^2 for all i ∈ L (S.107), and Σ_{i∈L, j∈L^c} r_{i,j}^{−D} ≤ C_{occ,2}^2 |L| log(en) (S.108).
--
--   Differences from the source:
--   - generalization: P_i, Q_i built from the reference vectors |0⟩_i of Eq. (S.17) (top eigenvectors of the ground state’s one-site reduced states) → arbitrary unit reference vectors; no ground-state hypothesis; reason: the proof uses only that the P_i are rank-one projections (Eqs. (S.46)-(S.47) and the joint occupation basis); the paper’s choice is an instance
--   - encoding: (ℂ^d)^{⊗Λ}, operators and their operator norms → functions on configurations, complex matrices indexed by configurations, L2 operator norm; P_i, Q_i from unit reference vectors; Π_{X,z}, Π_{X,≤z} as sums of the sector projections ⊗_{S}Q ⊗_{X∖S}P; reason: Lean convention; for unit reference vectors these are the spectral projections of M_X (S.21), same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 4, p. 13 (PDF 28)

import Mathlib
import Definitions.hex_c5.hex_93.Def_CollectivityEntanglement_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 4 (Supplementary p. 13, PDF 28). For a nonempty proper `L ⊆ Λ` and an integer complement
cutoff `0 ≤ m₀ ≤ |L^c|`, with `C_{occ,1}`, `C_{occ,2}` of Eq. (S.106) and `F_α(n, m)` of Eq. (S.105):
`‖Π_{L^c,≤m₀} Σ_{j∈L^c} r_{i,j}^{D−2α} Q_j Π_{L^c,≤m₀}‖ ≤ C_{occ,1}² F_α(n, m₀)²` for all `i ∈ L`, and
`Σ_{i∈L, j∈L^c} r_{i,j}^{−D} ≤ C_{occ,2}² |L| log(en)`. -/
theorem lemma_4 (D d : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) (hd : 2 ≤ d)
    (bc : BC) (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (e : RefVecs (microDims D ℓ d)) (he : e.IsUnit)
    (L : Finset (Site D ℓ)) (hL : L.Nonempty) (hLc : Lᶜ.Nonempty) (m0 : ℕ) (hm0 : m0 ≤ Lᶜ.card) :
    (∀ i ∈ L, opNorm (piLe e Lᶜ m0 *
        (∑ j ∈ Lᶜ, (((dist bc i j : ℝ) ^ ((D : ℝ) - 2 * α) : ℝ) : ℂ) • Qproj e j) * piLe e Lᶜ m0) ≤
      Cocc1 D α ^ 2 * Fnm D α (nSites D ℓ) m0 ^ 2) ∧
    ∑ i ∈ L, ∑ j ∈ Lᶜ, (dist bc i j : ℝ) ^ (-(D : ℝ)) ≤
      Cocc2 D ^ 2 * L.card * Real.log (Real.exp 1 * nSites D ℓ) := by sorry

end CollectivityEntanglement
