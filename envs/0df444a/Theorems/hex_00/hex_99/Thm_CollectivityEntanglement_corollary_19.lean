-- Prove2me | Theorems.hex_00.hex_99.Thm_CollectivityEntanglement_corollary_19
-- name    : CollectivityEntanglement.corollary_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:45:56.204005+00:00
-- url     : https://prove2.me/theorems/0099cf2c-18e2-5e0e-ba0a-a966b600a094
-- title:
--   Corollary 19 — optimality of the logarithmic bound and of the threshold (D+1)/2
-- statement:
--   For every D ≥ 1 and 0 ≤ α < D/2, the family H_F (S.730) has, for all sufficiently large even ℓΛ, a unique ground state with a uniformly positive spectral gap and S_A(|Ω_F⟩) ≥ c_{D,α} log n; with Theorem 1 the logarithmic arbitrary-cut bound is optimal in its system-size dependence even for regular codimension-one cuts. For D ≥ 2: at α = (D+1)/2 the same holds with S_A(|Ω_F⟩) ≥ c_D(log n)^2; for every (D+1)/2 < α < (3D+1)/4 with S_A(|Ω_F⟩) ≥ c_{D,α} n^{(2α−D−1)/D} log n. Consequently, under the microscopic assumptions, a universal polylogarithmic entropy bound for regular codimension-one cuts cannot hold throughout any right neighbourhood of α = (D+1)/2.
--
--   Differences from the source:
--   - encoding: normalized pure ground state |Ω_F⟩ → IsGroundVec: unit eigenvector for the lowest eigenvalue E₀(H_F) (degenerate ground spaces allowed); reason: same instances
--   - encoding: "for all sufficiently large even ℓ_Λ" → ∃ ℓ₀ with the statement for every even ℓ ≥ ℓ₀; reason: same instances
--   - reading: "a unique ground state with a uniformly positive spectral gap" → ∃ δ > 0 with ∆_F ≥ δ for all large even ℓ_Λ (∆_F counts multiplicity, so ∆_F > 0 is uniqueness); reason: the brief’s reading
--   - reading: "Together with Theorem 1 … optimal … even for regular codimension-one cuts" → second conjunct: H_F with its decomposition satisfies the microscopic assumptions with d = 2, J = µ₀ = 1, a fixed ḡ and ∆ = any δ ≤ ∆_F, and the half cut satisfies the covering hypothesis with θ = (D−1)/D; reason: the paper’s argument for the optimality claim (p. 77: "belongs to the same microscopic class … whenever its ground state is unique and uniformly gapped")
--   - reading: "a universal polylogarithmic entropy bound cannot hold throughout any right neighborhood of α = (D+1)/2" → ∀ δ > 0 ∃ α ∈ ((D+1)/2, (D+1)/2 + δ), α < D, with ¬UniversalPolylogRegularCut D α (for all fixed microscopic parameters and C_A ∃ C, a, n₀ with S_A ≤ C log(en)^a for every admissible H and covered cut); reason: formalization of the informal optimality sentence
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Corollary 19, p. 77 (PDF 92)

import Mathlib
import Definitions.hex_71.hex_c3.Def_CollectivityEntanglement_Boson

set_option autoImplicit false

open scoped BigOperators Matrix

namespace CollectivityEntanglement

open Classical

/-- Corollary 19 (Supplementary p. 77, PDF 92). For every `D ≥ 1` and `0 ≤ α < D/2` the family
`H_F` (Eq. (S.730)) has, for all sufficiently large even `ℓ_Λ`, a unique ground state with a uniformly
positive spectral gap and `S_A(|Ω_F⟩) ≥ c_{D,α} log n`; together with Theorem 1 the logarithmic
arbitrary-cut bound is optimal in its system-size dependence, even for regular codimension-one cuts
(the family belongs to the microscopic class with `J = µ₀ = 1`, `d = 2`, and the half cut is a
regular codimension-one cut). For `D ≥ 2`: at `α = (D+1)/2` the same holds with
`S_A(|Ω_F⟩) ≥ c_D (log n)²`; for every `(D+1)/2 < α < (3D+1)/4` with
`S_A(|Ω_F⟩) ≥ c_{D,α} n^{(2α−D−1)/D} log n`. Consequently, under the microscopic assumptions, a
universal polylogarithmic entropy bound for regular codimension-one cuts cannot hold throughout any
right neighbourhood of `α = (D+1)/2`. -/
theorem corollary_19 :
    (∀ (D : ℕ) (α : ℝ), 1 ≤ D → 0 ≤ α → α < (D : ℝ) / 2 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ → δ ≤ gapF D ℓ α ∧
        ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
          c * Real.log (nSites D ℓ) ≤ entEntropy ψ (halfA D ℓ)) ∧
    (∀ (D : ℕ) (α : ℝ), 1 ≤ D → 0 ≤ α → α < D →
      ∃ gbar CA : ℝ, ∀ ℓ : ℕ, 2 ≤ ℓ → Even ℓ →
        CoverCond BC.open_ (halfA D ℓ) CA (((D : ℝ) - 1) / D) ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ gapF D ℓ α → ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
          MicroAssump BC.open_ α 1 1 gbar δ (hF D ℓ α) ψ (E0 (HF D ℓ α))) ∧
    (∀ (D : ℕ) (α : ℝ), 2 ≤ D → α = ((D : ℝ) + 1) / 2 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ → δ ≤ gapF D ℓ α ∧
        ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
          c * Real.log (nSites D ℓ) ^ 2 ≤ entEntropy ψ (halfA D ℓ)) ∧
    (∀ (D : ℕ) (α : ℝ), 2 ≤ D → ((D : ℝ) + 1) / 2 < α → α < (3 * (D : ℝ) + 1) / 4 →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ ℓ0 : ℕ, ∀ ℓ : ℕ, ℓ0 ≤ ℓ → Even ℓ → δ ≤ gapF D ℓ α ∧
        ∀ ψ : Vec (microDims D ℓ 2), IsGroundVec (HF D ℓ α) ψ →
          c * (nSites D ℓ : ℝ) ^ ((2 * α - D - 1) / D) * Real.log (nSites D ℓ) ≤
            entEntropy ψ (halfA D ℓ)) ∧
    (∀ D : ℕ, 2 ≤ D → ∀ δ : ℝ, 0 < δ → ∃ α : ℝ, ((D : ℝ) + 1) / 2 < α ∧
      α < ((D : ℝ) + 1) / 2 + δ ∧ α < D ∧ ¬ UniversalPolylogRegularCut D α) := by sorry

end CollectivityEntanglement
