-- Prove2me | solution 1 for ScenarioApproach.Removal.violation_le_epsK
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:24:35.021158+00:00
-- url     : https://prove2.me/submissions/81ffc809-04da-4e7e-9544-4ceaabd71117

import Mathlib
import Definitions.hex_a0.hex_93.Def_ScenarioApproach_Generalization_violation
import Definitions.hex_b2.hex_f7.Def_ScenarioApproach_Removal_scenarioProgram
import Definitions.hex_40.hex_ab.Def_ScenarioApproach_Removal_epsK
import Theorems.hex_72.hex_58.Thm_ScenarioApproach_Removal_violation_tail_le_removal_bound
import Theorems.hex_1c.hex_eb.Thm_ScenarioApproach_Removal_removal_bound_at_epsK_le

open MeasureTheory
open ScenarioApproach.Removal

theorem solution {d N k : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hconv : ConvexClosedConstraints Θ Θδ)
    (hexu : ExistsUniqueSolution Θ Θδ c)
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Δ | p.1 ∈ Θδ p.2})
    (hsol_meas : ∀ (m : ℕ) (θs : (Fin m → Δ) → EuclideanSpace ℝ (Fin d)),
      (∀ ω, IsSolution Θ Θδ c ω (θs ω)) → Measurable θs)
    (hd : 1 ≤ d) (hN : d ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N)
    (I : (Fin N → Δ) → Finset (Fin N)) (hIcard : ∀ ω, (I ω).card = k)
    (θk : (Fin N → Δ) → EuclideanSpace ℝ (Fin d))
    (hθk : ∀ ω, IsSolutionWithout Θ Θδ c ω (I ω) (θk ω))
    (hviol : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin N => P)), ∀ i ∈ I ω, θk ω ∉ Θδ (ω i))
    (hθk_meas : Measurable θk)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ENNReal.ofReal (1 - β) ≤
      Measure.pi (fun _ : Fin N => P) {ω | ScenarioApproach.Generalization.violation P Θδ (θk ω) ≤ epsK N k d β} := by
  set μ := Measure.pi (fun _ : Fin N => P)
  set S := {ω : Fin N → Δ | ScenarioApproach.Generalization.violation P Θδ (θk ω) ≤ epsK N k d β}
  have hV1 : ∀ ω, ScenarioApproach.Generalization.violation P Θδ (θk ω) ≤ 1 := by
    intro ω
    unfold ScenarioApproach.Generalization.violation
    have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P)
      (s := ScenarioApproach.Generalization.violationSet Θδ (θk ω)))
    simpa using this
  by_cases he : epsK N k d β ≤ 1
  swap
  · have : S = Set.univ := by
      ext ω; simp only [S, Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact (hV1 ω).trans (le_of_lt (not_le.1 he))
    rw [this, measure_univ]
    calc ENNReal.ofReal (1 - β) ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 := ENNReal.ofReal_one
  have hN1 : 1 ≤ N := hd.trans hN
  -- nonnegativity of ε_k
  have he0 : 0 ≤ epsK N k d β := by
    unfold epsK
    have h1 : 0 ≤ Real.log ((k : ℝ) + d - 1) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith)
    have h2 : 0 ≤ Real.log (1 / β) := Real.log_nonneg (by rw [le_div_iff₀ hβ0]; linarith)
    have h3 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  have htail := violation_tail_le_removal_bound P Θ Θδ c hconv hexu hmeas hsol_meas hd hN hkN I
    hIcard θk hθk hviol hθk_meas (epsK N k d β) he0 he
  have hb := removal_bound_at_epsK_le N k d hk hd hN1 β hβ0 hβ1 he
  have hSc : Sᶜ = {ω | epsK N k d β < ScenarioApproach.Generalization.violation P Θδ (θk ω)} := by
    ext ω; simp [S]
  have hSm : MeasurableSet S := by
    have hVm : Measurable (ScenarioApproach.Generalization.violation P Θδ) := by
      unfold ScenarioApproach.Generalization.violation ScenarioApproach.Generalization.violationSet
      exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hmeas.compl)
    exact measurableSet_le (hVm.comp hθk_meas) measurable_const
  have hc : μ Sᶜ ≤ ENNReal.ofReal β := by
    rw [hSc]; exact htail.trans (ENNReal.ofReal_le_ofReal hb)
  have hsum : μ S + μ Sᶜ = 1 := by rw [measure_add_measure_compl hSm, measure_univ]
  calc ENNReal.ofReal (1 - β) = 1 - ENNReal.ofReal β := by
        rw [ENNReal.ofReal_sub _ hβ0.le, ENNReal.ofReal_one]
    _ ≤ 1 - μ Sᶜ := tsub_le_tsub_left hc _
    _ = μ S := by rw [← hsum, ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
