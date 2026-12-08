-- Prove2me | Theorems.hex_2a.hex_3f.Thm_CollectivityEntanglement_proposition_1
-- name    : CollectivityEntanglement.proposition_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:41:37.839497+00:00
-- url     : https://prove2.me/theorems/2a3fb8f0-7f01-52e9-b2d2-e980098b3900
-- title:
--   Proposition 1 — the dimer obstruction: Kac bound, unique uniformly gapped ground state, S_A = Θ(n^{2α/D−1} log n)
-- statement:
--   Assume n is even and Λ admits a nearest-neighbour perfect matching M. For qubits let ε_n := n^{−β} and H_dimer := Σ_i (1 − σ^z_i)/2 − ε_n Σ_{(i,j)∈M} σ^x_iσ^x_j. H_dimer satisfies (S.7) with J = µ0 = 1, has a unique ground state |Ω_dimer⟩ and a gap bounded below uniformly in n; a cut containing exactly one endpoint of every dimer has S_A(|Ω_dimer⟩) = Θ(n^{2α/D−1} log n).
--
--   Differences from the source:
--   - generalization: "a gap bounded below uniformly in n" → the gap is at least √2 − 1 for every n ≥ n₀; reason: the proof computes the gap √(1+ε_n²) − ε_n ≥ √2 − 1 (Eq. (S.30)); an explicit uniform lower bound implies the printed statement
--   - reading: S_A(|Ω_dimer⟩) = Θ(n^{2α/D−1} log n) → ∃ c, C > 0 depending only on D, α and ∃ n₀ with c n^{2α/D−1} log n ≤ S_A ≤ C n^{2α/D−1} log n for all n ≥ n₀; reason: Θ is two-sided with constants depending only on the fixed parameters (p. 78 convention); the proof gives S_A = (n/2)h₂(p_n) exactly
--   - encoding: nearest-neighbour perfect matching M, n even → a fixed-point-free involution m with r_{x,m(x)} = 1 (n even follows); the cut contains exactly one endpoint of each dimer: x ∈ A ↔ m(x) ∉ A; reason: same instances
--   - encoding: "satisfies Eq. (S.7) with J = µ₀ = 1" → valid two-local decomposition and KacPairBound with J = µ₀ = 1; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Proposition 1, p. 5 (PDF 20)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Proposition 1 (Supplementary p. 5, PDF 20). Assume `n` is even and `Λ` admits a
nearest-neighbour perfect matching `M`. For qubits let `ε_n := n^{−β}` and
`H_dimer := Σ_i (1 − σ^z_i)/2 − ε_n Σ_{(i,j)∈M} σ^x_iσ^x_j`. Then `H_dimer` satisfies (S.7) with
`J = µ₀ = 1`, has a unique ground state `|Ω_dimer⟩` and a gap bounded below uniformly in `n`
(here: by `√2 − 1`); a cut containing exactly one endpoint of every dimer has
`S_A(|Ω_dimer⟩) = Θ(n^{2α/D−1} log n)`, the constants of `Θ` depending only on `D` and `α`. -/
theorem proposition_1 (D : ℕ) (α : ℝ) (hD : 1 ≤ D) (hα0 : 0 ≤ α) (hαD : α < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n0 : ℕ, ∀ (bc : BC) (ℓ : ℕ), n0 ≤ nSites D ℓ →
      ∀ m : Site D ℓ → Site D ℓ, IsNNPerfectMatching bc m →
      ∀ A : Finset (Site D ℓ), (∀ x, x ∈ A ↔ m x ∉ A) →
        (hDimer α m).IsValid ∧ KacPairBound bc α 1 1 (hDimer α m) ∧
        ∃ (Ω : Vec (microDims D ℓ 2)) (E : ℝ),
          IsGappedGroundState (hDimer α m).ham Ω E (Real.sqrt 2 - 1) ∧
          c * (nSites D ℓ : ℝ) ^ (2 * α / D - 1) * Real.log (nSites D ℓ) ≤ entEntropy Ω A ∧
          entEntropy Ω A ≤ C * (nSites D ℓ : ℝ) ^ (2 * α / D - 1) * Real.log (nSites D ℓ) := by sorry

end CollectivityEntanglement
