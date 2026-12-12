-- Prove2me | Theorems.hex_1a.hex_10.Thm_ExPostPrivacy_whitehouse_lemma_B_2
-- name    : ExPostPrivacy.whitehouse_lemma_B_2
-- status  : Proved
-- author  : @madhavs
-- created : 2026-12-12T03:54:40.492389+00:00
-- url     : https://prove2.me/theorems/1a10c369-2b76-5e71-bb44-85a7e38c2e66
-- title:
--   Whitehouse Lemma B.2 — Five Brownian bridge properties
-- statement:
--   For a pinned Brownian path with independent initial vector, prove translation in law, the linear mean, the covariance formula, time and space scaling, and Gaussian path-law determination for Gaussian starts.
-- source:
--   Whitehouse et al. https://arxiv.org/pdf/2206.07234 Lemma B.2, pp. 15–16

import Definitions.hex_34.hex_82.Def_ExPostPrivacy_Bridges

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExPostPrivacy

theorem whitehouse_lemma_B_2 {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (B : ℝ≥0 → Ω → Vec d) (hB : VectorBM B μ)
    (A : Ω → Vec d) (hA : Measurable A) (b : Vec d)
    (hind : IndepFun A (fun w t => B t w) μ)
    (T : ℝ≥0) (hT : 0 < T) :
    let X := pinned T A b B
    (∀ (A' : Ω → Vec d) (b' : Vec d), Measurable A' →
      IndepFun A' (fun w => (A w, fun t : Set.Iic T => X t.val w)) μ →
      segmentLaw μ T (fun t w => X t w + interpolate ((t : ℝ)/T) (A' w) b') =
        segmentLaw (μ.prod μ) T (pinned T (fun p => A p.1 + A' p.1) (b+b')
          (fun t p => B t p.2))) ∧
    (Integrable A μ → ∀ t ≤ T, (∫ w, X t w ∂μ) =
      interpolate ((t : ℝ)/T) (∫ w, A w ∂μ) b) ∧
    (MemLp A 2 μ → ∀ s ≤ T, ∀ t ≤ T, ∀ i j, bridgeCov μ X s t i j =
      (1-(s : ℝ)/T)*(1-(t : ℝ)/T) * covariance (fun w => A w i) (fun w => A w j) μ +
      (if i = j then min (s : ℝ) (t : ℝ) - (s : ℝ)*t/T else 0)) ∧
    (∀ C : ℝ≥0, 0 < C →
      segmentLaw μ (C*T) (fun t w => Real.sqrt C • X (t/C) w) =
        segmentLaw μ (C*T) (pinned (C*T) (fun w => Real.sqrt C • A w) (Real.sqrt C • b) B)) ∧
    (HasGaussianLaw A μ → determinedGaussian μ T X) := by sorry

end ExPostPrivacy
