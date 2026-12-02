-- Prove2me | Theorems.hex_00.hex_08.Thm_AvramDividend_Penalty2015_lemma3_3
-- name    : AvramDividend.Penalty2015.lemma3_3
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T07:13:56.115051+00:00
-- url     : https://prove2.me/theorems/000849c3-ecc6-5c13-8aa5-39731141b371
-- title:
--   Lemma 3.3 (Continuity, estimates and uniform integrability)
-- statement:
--   The optimal value is continuous on nonnegative reserves and satisfies the intervention inequality. The absolute discounted ruin payoff is uniformly bounded in expectation over initial reserves and policies. For each initial reserve the expected pathwise supremum of discounted surviving reserves, stopped dividend receipts and discounted surplus range is finite. The affine bounds in part (iii) hold and each controlled value process is a uniformly integrable supermartingale.
--
--   Use the corrected inclusive ruin-clock convention and the prescribed terminal penalty at actual ruin.
-- source:
--   Avram, Palmowski and Pistorius (2015), doi:10.1214/14-AAP1038, Lemma 3.3.

import Definitions.hex_f6.hex_5e.Def_AvramDividend_Penalty2015_ControlledVerification
open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace AvramDividend.Penalty2015

open _root_.AvramDividend.Classical

theorem lemma3_3 {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskAssumptions L)
    (q K : ℝ) (hq : 0 < q) (hK : 0 ≤ K)
    (w : ℝ → ℝ) (hw : IsPenalty L.ν w)
 :
    let v := optimalValue L .through q K w
    ContinuousOn v (Ici 0) ∧ GradientBound K v (Ici 0) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ y ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ,
      IsPolicy L q K y D →
      (∫ ω, |discountedPayoff q (controlledSurplus L y D) w
        (strictRuin L y D) ω| ∂P) ≤ C) ∧
    (∀ x ≥ 0, ∃ C : ℝ≥0∞, C < ⊤ ∧
      (lintegral P (fun ω => (⨆ (D : {D : ℝ≥0 → Ω → ℝ // IsPolicy L q K x D}) (t : ℝ≥0),
        ENNReal.ofReal
          ((if (t : ℝ≥0∞) < strictRuin L x D.1 ω then
              Real.exp (-q * (t : ℝ)) * controlledSurplus L x D.1 t ω else 0) +
            stoppedRegulator q D.1
              (fun ξ => min (t : ℝ≥0∞) (strictRuin L x D.1 ξ)) ω +
            (∫ s in Icc (0 : ℝ) (t : ℝ), Real.exp (-q * s) *
              ((⨆ u : Icc (0 : ℝ≥0) s.toNNReal, L.X u.1 ω) -
                ⨅ u : Icc (0 : ℝ≥0) s.toNNReal, L.X u.1 ω)))))) ≤ C) ∧
    (∀ x ≥ 0, v 0 - K ≤ v x - x ∧ v x - x ≤ 1 / phi L q) ∧
    ∀ x ≥ 0, ∀ D : ℝ≥0 → Ω → ℝ, IsPolicy L q K x D →
      Supermartingale (controlledValueProcess L .through q K x w v D) 𝓕 P ∧
      UniformIntegrable (controlledValueProcess L .through q K x w v D) 1 P := by
  sorry

end AvramDividend.Penalty2015
