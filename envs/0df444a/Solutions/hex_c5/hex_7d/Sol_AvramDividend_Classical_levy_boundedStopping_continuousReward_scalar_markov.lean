-- Prove2me | solution 1 for AvramDividend.Classical.levy_boundedStopping_continuousReward_scalar_markov
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:01:33.308527+00:00
-- url     : https://prove2.me/submissions/5f9a50a4-76df-4dc6-bb84-dffdd400320c

import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_10.hex_2a.Thm_AvramDividend_Classical_levy_boundedStopping_grid_ennrealFutureReward_limit
import Theorems.hex_14.hex_d2.Thm_AvramDividend_Classical_levy_upperGrid_stoppedHistory_scalar_markov
import Theorems.hex_bb.hex_89.Thm_AvramDividend_Classical_levy_stoppedHistory_gridFutureReward_measurable
import Theorems.hex_c1.hex_8a.Thm_AvramDividend_Classical_lintegral_stoppedEvent_reward_tendsto_of_bounded
import Theorems.hex_8c.hex_b6.Thm_AvramDividend_Classical_stoppedHistory_event_measurable
import Mathlib
import Theorems.hex_8d.hex_0c.Thm_AvramDividend_Classical_levy_boundedStopping_continuousMeasurableReward_scalar_markov

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (τ : Ω → ℝ≥0)
    (hstop : IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)))
    (T : ℝ≥0) (hτT : ∀ ω, τ ω ≤ T)
    (A : Set Ω)
    (hA : ∀ s : ℝ≥0,
      MeasurableSet[𝓕 s] (A ∩ {ω : Ω | τ ω ≤ s}))
    (g : (ℝ≥0 → ℝ) → ℝ≥0∞) (hg : Continuous g)
    (C : ℝ≥0∞) (hbound : ∀ y, g y ≤ C)
    (hfin : (∫⁻ _ : Ω, C ∂P) ≠ ∞) :
    (∫⁻ ω, Set.indicator A
      (fun ω' : Ω => g (fun t : ℝ≥0 =>
        X.X (τ ω' + t) ω' - X.X (τ ω') ω')) ω ∂P) =
    P A * (∫⁻ y, g y ∂(Measure.map
      (fun ω : Ω => fun t : ℝ≥0 => X.X t ω) P)) := by
  classical
  have hgm : Measurable g := by
    let X := ℝ≥0 → ℝ
    let e := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph
    let f : C(X, ℝ) :=
      ⟨fun x => (e (g x) : ℝ),
        continuous_subtype_val.comp (e.continuous.comp hg)⟩

    let A : Subalgebra ℝ C(X, ℝ) :=
      { carrier := {p | Measurable (p : X → ℝ)}
        add_mem' := by
          intro a b ha hb
          exact Measurable.add ha hb
        mul_mem' := by
          intro a b ha hb
          exact Measurable.mul ha hb
        algebraMap_mem' := by
          intro r
          exact measurable_const }

    have hsep : A.SeparatesPoints := by
      intro x y hxy
      obtain ⟨i, hi⟩ := not_forall.mp (mt funext hxy)
      let p : C(X, ℝ) := ⟨fun z => z i, continuous_apply i⟩
      have hp : p ∈ A := by
        change Measurable (fun z : X => z i)
        exact measurable_pi_apply i
      exact ⟨(p : X → ℝ), ⟨p, hp, rfl⟩, hi⟩

    let K (n : ℕ) : Set X :=
      Set.univ.pi (fun _ : ℝ≥0 => Set.Icc (-(n : ℝ)) (n : ℝ))
    have hK (n : ℕ) : IsCompact (K n) :=
      isCompact_univ_pi fun _ => isCompact_Icc

    let clip (n : ℕ) (x : X) : X :=
      fun i => min (n : ℝ) (max (-(n : ℝ)) (x i))
    have hmem (n : ℕ) (x : X) : clip n x ∈ K n := by
      intro i _
      have hn : 0 ≤ (n : ℝ) := by positivity
      exact ⟨le_min (by linarith) (le_max_left _ _),
        min_le_left _ _⟩
    have hmclip (n : ℕ) : Measurable (clip n) := by
      apply measurable_pi_iff.mpr
      intro i
      exact Measurable.min measurable_const
        (Measurable.max measurable_const (measurable_pi_apply i))
    have hclip (x : X) : Tendsto (fun n => clip n x) atTop (nhds x) := by
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_const_nhds.congr'
      filter_upwards
        [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (abs (x i))]
        with n hn
      obtain ⟨hlo, hhi⟩ := abs_le.mp hn
      simp [clip, max_eq_right hlo, min_eq_right hhi]

    have approx (n : ℕ) :
        ∃ p : C(X, ℝ), p ∈ A ∧
          ∀ x ∈ K n, ‖p x - f x‖ < 1 / ((n : ℝ) + 1) :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hsep f (hK n) (by positivity)
    choose p hp herr using approx

    have hf : Measurable (f : X → ℝ) := by
      apply measurable_of_tendsto_metrizable
        (f := fun n x => p n (clip n x))
      · intro n
        exact (show Measurable (p n : X → ℝ) from hp n).comp (hmclip n)
      · apply tendsto_pi_nhds.mpr
        intro x
        apply ((f.continuous.tendsto x).comp (hclip x)).congr_dist
        refine squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
          (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
        intro n
        change dist (f (clip n x)) (p n (clip n x)) ≤ _
        rw [dist_comm, dist_eq_norm]
        exact (herr n (clip n x) (hmem n x)).le

    have he : Measurable (fun x : X => e (g x)) :=
      hf.subtype_mk (h := fun x => (e (g x)).property)
    simpa only [Function.comp_def, Homeomorph.symm_apply_apply] using
      e.symm.continuous.measurable.comp he
  exact levy_boundedStopping_continuousMeasurableReward_scalar_markov X τ hstop T hτT A hA g hg hgm C hbound hfin
