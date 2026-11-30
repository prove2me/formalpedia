-- Prove2me | solution 1 for ScenarioApproach.Removal.violation_tail_le_binomial_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:12:42.681683+00:00
-- url     : https://prove2.me/submissions/54c6fb8a-5e4b-4d15-8356-55adb7f815db

import Mathlib
import Definitions.hex_a0.hex_93.Def_ScenarioApproach_Generalization_violation
import Definitions.hex_b2.hex_f7.Def_ScenarioApproach_Removal_scenarioProgram
import Theorems.hex_3f.hex_31.Thm_ScenarioApproach_Generalization_violation_tail_le_binomial_sum

open MeasureTheory

theorem solution {d N : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hconv : ScenarioApproach.Removal.ConvexClosedConstraints Θ Θδ)
    (hexu : ScenarioApproach.Removal.ExistsUniqueSolution Θ Θδ c)
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Δ | p.1 ∈ Θδ p.2})
    (hd : 1 ≤ d) (hN : d ≤ N)
    (θstar : (Fin N → Δ) → EuclideanSpace ℝ (Fin d))
    (hθstar : ∀ ω, ScenarioApproach.Removal.IsSolution Θ Θδ c ω (θstar ω))
    (hθstar_meas : Measurable θstar)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure.pi (fun _ : Fin N => P) {ω | ε < ScenarioApproach.Generalization.violation P Θδ (θstar ω)} ≤
      ENNReal.ofReal (∑ i ∈ Finset.range d,
        (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
  obtain ⟨h1, h2, h3⟩ := hconv
  exact ScenarioApproach.Generalization.violation_tail_le_binomial_sum P c Θ Θδ h1 h2
    (fun δ => (h3 δ).1) (fun δ => (h3 δ).2) (fun m ω => hexu m ω) hmeas θstar hθstar
    hθstar_meas hd hN ε hε0 hε1
