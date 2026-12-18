-- Prove2me | Theorems.hex_06.hex_3a.Thm_CollectivityEntanglement_lemma_8
-- name    : CollectivityEntanglement.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:28.332883+00:00
-- url     : https://prove2.me/theorems/063a2589-13e4-5445-9cb7-53434df1d91e
-- title:
--   Lemma 8 — gap–variance bound for one-site sums: δVar_ω(Σa_i) ≤ 4gΣ‖a_i‖²
-- statement:
--   Let K = K† = Σ_i k_i + Σ_{i<j} k_{ij} with k_i on i, k_{ij} on {i,j} (k_{ji} := k_{ij}), unique ground state |ω⟩, gap δ, max_i(‖k_i‖ + Σ_{j≠i}‖k_{ij}‖) ≤ g. Then for Hermitian one-site operators a_i, δ·Var_ω(Σ_i a_i) ≤ 4g Σ_i ‖a_i‖^2, with Var_ω(A) := ⟨ω|A^2|ω⟩ − ⟨ω|A|ω⟩^2. No assumption on the individual site dimensions.
--
--   Differences from the source:
--   - encoding: K two-local with unique ground state and gap δ; Hermitian one-site a_i → valid TwoLocal decomposition, IsGappedGroundState with δ > 0; a_i = u_i ⊗ 1 with u_i Hermitian; arbitrary site dimensions; reason: same instances
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Lemma 8, p. 21 (PDF 36)

import Mathlib
import Definitions.hex_07.hex_00.Def_CollectivityEntanglement_Hamiltonian

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Lemma 8 (Supplementary p. 21, PDF 36). Let `K = K† = Σ_i k_i + Σ_{i<j} k_{ij}` be two-local
(`k_{ji} := k_{ij}`) with unique ground state `|ω⟩`, gap `δ` and `max_i(‖k_i‖ + Σ_{j≠i}‖k_{ij}‖) ≤ g`.
For Hermitian one-site operators `a_i`, `δ Var_ω(Σ_i a_i) ≤ 4g Σ_i ‖a_i‖²`, with
`Var_ω(A) := ⟨ω|A²|ω⟩ − ⟨ω|A|ω⟩²`. No assumption is made on the site dimensions. -/
theorem lemma_8 {ι : Type*} [Fintype ι] [DecidableEq ι] {dims : ι → ℕ} (k : TwoLocal dims)
    (hk : k.IsValid) (ω : Vec dims) (E δ g : ℝ) (hδ : 0 < δ)
    (hω : IsGappedGroundState k.ham ω E δ)
    (hg : ∀ i, opNorm (k.h1 i) + ∑ j ∈ (Finset.univ.filter fun j => j ≠ i), opNorm (k.h2 i j) ≤ g)
    (a : (i : ι) → Matrix (Fin (dims i)) (Fin (dims i)) ℂ) (ha : ∀ i, (a i).IsHermitian) :
    δ * variance (∑ i, siteOp i (a i)) ω ≤ 4 * g * ∑ i, opNorm (siteOp (dims := dims) i (a i)) ^ 2 := by sorry

end CollectivityEntanglement
