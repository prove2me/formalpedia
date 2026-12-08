-- Prove2me | Theorems.hex_3f.hex_57.Thm_CovariantLearning_corollary_9
-- name    : CovariantLearning.corollary_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:59:43.219788+00:00
-- url     : https://prove2.me/theorems/3f57101d-d841-5a00-a1b0-9719ee149e50
-- title:
--   Corollary 9 — covariant channels: diamond O((D′_G + K_G log η⁻¹)/ε²), Choi O((C′_G + log η⁻¹)/ε²) parallel queries
-- statement:
--   **Corollary 9** (learning covariant channels in diamond and Choi trace distance with high probability), arXiv:2609.39280v1, p. 32. There is a universal `C > 0` such that for every compact `G`, continuous unitary representations `U₁` on `I`, `U₂` on `O`, with `m_λ` the multiplicities of `U₁` and `M_λ` those of `U₁ ⊗ Ū₂ ⊗ U₂` (Eqs. (93)-(94)), `0 < η ≤ 1/2`, `0 < ε ≤ 1`: some parallel protocol with `n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries outputs channels `Λ̂` with `Prob[d_⋄(Λ, Λ̂) > ε] ≤ η`, and some parallel protocol with `n ≤ C (C′_G + log η⁻¹)/ε²` queries has `Prob[d_tr(ρ_Λ, ρ_Λ̂) > ε] ≤ η`, for every `Λ ∈ CovChan_G(I, O)`.
--
--   Differences from the source:
--   - reading: a compact group G and a (finite-dimensional) unitary representation, decomposed by Peter–Weyl and integrated with Haar measure → a compact topological group and a continuous homomorphism U : G →* U(ℂ^ι); reason: Peter–Weyl and the Haar integrals the paper uses presuppose continuity; finite groups carry the discrete topology and are included
--   - encoding: the isotypic data d_λ, m_λ (and M_λ) of the representations → quantified over every isotypic decomposition (a unitary T with T U(g) T† = ⊕_λ U_λ(g) ⊗ 1, U_λ irreducible and pairwise inequivalent; common labels for the two representations); reason: dimensions and multiplicities do not depend on the chosen decomposition; labels with m_λ = 0 contribute 0 to every sum, as in the paper's convention
--   - encoding: POVMs on the collective input with (continuous) outcomes → a measurement is encoded by its outcome law: an affine map from density operators to probability measures on a Borel outcome space; reason: affine maps from states to probability measures are exactly the POVMs A ↦ Tr[ρE(A)]
--   - encoding: an estimate Λ̂ (a channel) → the estimate is reported by its Choi operator J, Λ̂ = choiToMap J, and the law gives no mass to non-channel J; reason: Choi–Jamiołkowski is a bijection between channels and their Choi operators
--   - reading: Landau notation O, Θ, Ω (and poly, polylog) → explicit existential constants chosen before every parameter they do not carry as a subscript; reason: Sec. 2.1 convention for O_x; poly/polylog read as C·(sum of the arguments + 2)^c resp. C·(log(…))^c
-- source:
--   arXiv:2609.39280v1, Corollary 9, p. 32

import Mathlib
import Definitions.hex_21.hex_96.Def_CovariantLearning_Basic
import Definitions.hex_c1.hex_8a.Def_CovariantLearning_Rep
import Definitions.hex_a5.hex_56.Def_CovariantLearning_Protocols

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder

namespace CovariantLearning

/-- **Corollary 9** (learning covariant channels in diamond and Choi trace distance with high
probability), arXiv:2609.39280v1, p. 32. There is a universal `C > 0` such that for every compact
`G`, continuous unitary representations `U₁` on `I`, `U₂` on `O`, with `m_λ` the multiplicities of
`U₁` and `M_λ` those of `U₁ ⊗ Ū₂ ⊗ U₂` (Eqs. (93)-(94)), `0 < η ≤ 1/2`, `0 < ε ≤ 1`: some parallel
protocol with `n ≤ C (D′_G + K_G log η⁻¹)/ε²` queries outputs channels `Λ̂` with
`Prob[d_⋄(Λ, Λ̂) > ε] ≤ η`, and some parallel protocol with `n ≤ C (C′_G + log η⁻¹)/ε²` queries has
`Prob[d_tr(ρ_Λ, ρ_Λ̂) > ε] ≤ η`, for every `Λ ∈ CovChan_G(I, O)`. -/
theorem corollary_9 :
    ∃ C : ℝ, 0 < C ∧
    ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
      {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (U₁ : G →* UMat ι) (U₂ : G →* UMat κ),
      Continuous (fun g => rm U₁ g) → Continuous (fun g => rm U₂ g) →
      ∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ] (dim m M : Λ → ℕ)
        (irr : ∀ l, G → Matrix (Fin (dim l)) (Fin (dim l)) ℂ)
        (T₁ : Matrix (IsoIdx Λ dim m) ι ℂ) (T₂ : Matrix (IsoIdx Λ dim M) ((ι × κ) × κ) ℂ),
      IsIsoDecomp (rm U₁) Λ dim m irr T₁ → IsIsoDecomp (dilRep (rm U₁) (rm U₂)) Λ dim M irr T₂ →
      ∀ η : ℝ, 0 < η → η ≤ 1 / 2 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∃ n : ℕ, (n : ℝ) ≤ C * (parD' m M + parK m * Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (r : ℕ) (P : ParProtocol ι κ n r (Matrix (ι × κ) (ι × κ) ℂ)),
          ∀ Λc ∈ covChan (rm U₁) (rm U₂), P.law Λc {J | ¬ IsChoiOfChannel J} = 0 ∧
            P.law Λc {J | ε < dDiamond Λc (choiToMap J)} ≤ ENNReal.ofReal η) ∧
      (∃ n : ℕ, (n : ℝ) ≤ C * (parC' dim m M + Real.log (1 / η)) / ε ^ 2 ∧
        ∃ (r : ℕ) (P : ParProtocol ι κ n r (Matrix (ι × κ) (ι × κ) ℂ)),
          ∀ Λc ∈ covChan (rm U₁) (rm U₂), P.law Λc {J | ¬ IsChoiOfChannel J} = 0 ∧
            P.law Λc {J | ε < choiDist Λc (choiToMap J)} ≤ ENNReal.ofReal η) := by sorry

end CovariantLearning
