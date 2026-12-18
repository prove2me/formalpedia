-- Prove2me | solution 1 for UnanimousConsent.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:02:34.146515+00:00
-- url     : https://prove2.me/submissions/b249d7db-786e-45ad-951c-05399bf304c6

import Theorems.hex_8b.hex_71.Thm_UnanimousConsent_theorem_5_a
import Theorems.hex_8d.hex_f5.Thm_UnanimousConsent_theorem_5_b

open MeasureTheory Set UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (h5 : E.IsSec5) :
    (E.F (Ici (priorMean E.G)) = 0 →
      (∀ M : Mechanism, M.IsAdmissible E →
        ∀ᵐ l ∂E.F, M.τ l {ψ | ψ ∈ M.P l ∧ 0 ≤ agentGain E.v l ψ} = 0) ∧
      (constMechanism (detTest E.G ∅) ∅).IsOptimal E) ∧
    (0 < E.F (Ici (priorMean E.G)) →
      ∃ M : Mechanism, M.IsOptimal E ∧
        ∃ (t : ℝ) (I : Finset (ℝ × ℝ)), I.card ≤ 2 ∧ (∀ ab ∈ I, ab.1 < ab.2) ∧
          (∃ l ∈ E.Λ, M.τ l = detTest E.G (thresholdSet t)) ∧
          ∀ l ∈ E.Λ, ∃ Θ₁ : Set ℝ,
            (Θ₁ = thresholdSet t ∨ ∃ ab ∈ I, Θ₁ = intervalSet ab.1 ab.2) ∧
            M.τ l = detTest E.G Θ₁ ∧ M.P l ⊆ {condPost E.G Θ₁}) :=
  ⟨theorem_5_a E hE h5, theorem_5_b E hE h5⟩
