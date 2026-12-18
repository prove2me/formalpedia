-- Prove2me | Theorems.hex_11.hex_c7.Thm_CalibMechDesign_explorationContinuationValue
-- name    : CalibMechDesign.explorationContinuationValue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:42:58.436956+00:00
-- url     : https://prove2.me/theorems/11c7d461-78f3-587d-8b96-fcef89d38b22
-- title:
--   Continuation value after a finite exploration phase
-- statement:
--   In a finite repeated mechanism there are exploratory record laws $d_s$ that distinguish exactly the distinct menus. For any length $n$ and continuation policy $D(h,t)$ there is an admissible strategy whose expected average payoff converges to
--   $$\sum_s\rho(s)\sum_h\left(\prod_{i<n}d_s(h_i)\right)\sum_t f(t)\sum_a \varphi(a\mid D(h,t),s)u(a,t,s).$$
--
--   Here $h$ is the initial exploration history. The continuation policy depends only on this history and the current type.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix D, proof of Lemma C.4, p. 64, (D.2). Uniform randomized exploration variant.

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic
open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
open Filter Topology

theorem CalibMechDesign.explorationContinuationValue {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Nonempty M]
    (ρ : Measure (Ω × E)) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A)
    (u : A → Θ → (Ω × E) → ℝ) :
    ∃ d : (Ω × E) → Rec Θ M A → ℝ, (∀ s, d s ∈ stdSimplex ℝ (Rec Θ M A)) ∧
      (∀ s j, d s = d j ↔ ∀ m, φ m s = φ m j) ∧
      ∀ (n : ℕ) (D : (Fin n → Rec Θ M A) → Θ → M), ∃ st : AgentStrategy Θ M A, IsRepStrategy st ∧
      Tendsto (fun T => avgPayoff ρ f a0 u (repeatedAsDyn φ) st T) atTop
        (𝓝 (∑ s, (ρ {s}).toReal * ∑ h : Fin n → Rec Θ M A, (∏ i, d s (h i)) *
          ∑ t, f t * ∑ a, φ (D h t) s a * u a t s)) := by sorry
