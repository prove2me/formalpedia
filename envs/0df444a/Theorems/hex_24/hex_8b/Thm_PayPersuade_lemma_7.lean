-- Prove2me | Theorems.hex_24.hex_8b.Thm_PayPersuade_lemma_7
-- name    : PayPersuade.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:55:47.523924+00:00
-- url     : https://prove2.me/theorems/248b8d09-6ad0-5415-8557-93b9e2225e6d
-- title:
--   Lemma 7 (Revelation Principle) — a fully revealing obedient contract gaining (2α−1)(1−δ)E_σ[Σδ^τ s_τ] (corrected: θ̄ ≤ s)
-- statement:
--   In the manager–worker game (Θ = [θ̲, θ̄], A = [θ̲, αθ̄ + (1−α)s], α ∈ [1/2, 1), i.i.d. states), assume θ̄ ≤ s. Let σ be obedient and s_τ the variance of Receiver's realized posterior in period τ. There is an obedient σ̂ that reveals the state in every period with V(σ̂) ≥ V(σ) + (2α − 1)(1 − δ) E_σ[Σ_τ δ^τ s_τ]. The bound includes α = 1/2.
--
--   Differences from the source:
--   - correction: A = [θ̲, αθ̄ + β] with s ∈ ℝ arbitrary → adds θ̄ ≤ s; reason: Receiver's ideal action θ must lie in A (p. 16), which for A = [θ̲, αθ̄+β] is θ̄ ≤ αθ̄ + (1−α)s, i.e. θ̄ ≤ s; the proofs use it ("θ and θ + b(θ), both of which are in A", p. 47; "each recommendation lies between θτ and αθτ+β, hence in A", p. 48). Without it the earned-autonomy recommendation θ + b(θ)/(1+Λ) exceeds max A for θ near θ̄ (uniform prior, s < θ̄), so no contract displays earned autonomy. Excluded: s < θ̄
--   - encoding: A as a nonempty action set → an instance argument Nonempty A; reason: implied by θ̲ ≤ θ̄ ≤ s; needed for the model to typecheck
-- source:
--   Daniel Luo, Paying and Persuading, arXiv:2503.06007v6, Lemma 7, p. 47

import Definitions.hex_ff.hex_d6.Def_PayPersuade_Autonomy

open MeasureTheory ProbabilityTheory

namespace PayPersuade

/-- Lemma 7 (Revelation Principle; arXiv:2503.06007v6, p. 47). Let `σ` be obedient and `s_τ` the
variance of Receiver's realized posterior in period `τ`. There is an obedient `σ̂` that reveals
the state in every period with `V(σ̂) ≥ V(σ) + (2α - 1)(1 - δ) E_σ[Σ_τ δ^τ s_τ]`.
(Correction: `θ̄ ≤ s`, so that Receiver's ideal action `θ` lies in `A`.) -/
theorem lemma_7 {θlo θhi α s : ℝ}
    (E : Env (Set.Icc θlo θhi) (Set.Icc θlo (α * θhi + (1 - α) * s)) Unit)
    (μ₀ : Belief (Set.Icc θlo θhi)) (hA : IsAutonomy E μ₀)
    [Nonempty (Set.Icc θlo (α * θhi + (1 - α) * s))] (hs : θhi ≤ s)
    (σ : Contract E μ₀) (hσ : Obedient σ (E.noInfoPenal μ₀)) :
    ∃ σhat : Contract E μ₀, Obedient σhat (E.noInfoPenal μ₀) ∧
      (∀ τ : ℕ, ∀ᵐ x ∂pathLaw σhat (E.noInfoPenal μ₀) RStrategy.obey,
        FullyReveals (σhat.experiment τ (x.hist τ))) ∧
      senValue σ (E.noInfoPenal μ₀) + (2 * α - 1) * (1 - E.δ) * discountedPosteriorVariance E μ₀ σ ≤
        senValue σhat (E.noInfoPenal μ₀) := by sorry

end PayPersuade
