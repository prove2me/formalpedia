-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.no_killing_explosion_probability_short_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:21:29.014609+00:00
-- url     : https://prove2.me/submissions/2e8a73cb-7e0f-4b3c-81f8-ceb9d6673d8c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_ea.hex_cb.Thm_Kyprianou_Ch10_Grey_finite_population_probability_is_zero_laplace
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hID : HasIdentifiedMechanism Y T) (hk : T.killing = 0) (hM : HasPathMarkov Y) :
    ∃ c : ℝ → ℝ,
      (∀ h ≥ 0, 0 ≤ c h) ∧ Tendsto (fun h => c h / h) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ (s h x a : Time),
        Y.law x ({w | Y.process s w ≤ (a : Mass)} ∩
          {w | Y.process (s+h) w = ⊤}) ≤ ENNReal.ofReal ((a : ℝ) * c h) := by
  obtain ⟨u,hODE,hLap⟩ := hID
  let c := fun h : ℝ => u h 0
  have hc : ∀ h ≥ 0, 0 ≤ c h := fun h hh => (hODE.2 h hh 0).1
  have hc0 : c 0 = 0 := by simpa [c] using hODE.1 0
  have hD : HasDerivWithinAt c 0 (Ici (0:ℝ)) 0 := by
    have H := (hODE.2 0 le_rfl 0).2
    simpa [c, hODE.1 0, Mechanism.psi, Mechanism.jumpIntegrand, hk] using H
  have hr : Tendsto (fun h => c h / h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := hasDerivWithinAt_iff_tendsto_slope.mp hD
    have hS : Ici (0:ℝ) \ {0} = Ioi 0 := by ext r; simp [lt_iff_le_and_ne,ne_comm]
    rwa [hS, show slope c 0 = (fun h => c h / h) by funext h; simp [slope_def_field,hc0]] at H
  refine ⟨c,hc,hr,?_⟩
  intro s h x a
  let μ := Y.law x
  letI : IsProbabilityMeasure μ := Y.probability x
  let A : Set Ω := {w | Y.process s w ≤ (a : Mass)}
  have hA : MeasurableSet A := measurableSet_le (Y.measurable_coordinate s) measurable_const
  have hHist : @MeasurableSet Ω (naturalPast Y s) A :=
    measurableSet_le ((Kyprianou.Ch10.Grey.population_natural_past Y).2.2 s s le_rfl) measurable_const
  have hMark := hM s h x A {⊤} hHist (measurableSet_singleton ⊤)
  simp only [Set.mem_singleton_iff] at hMark
  rw [hMark]
  have H (w : Ω) (hw : w ∈ A) :
      extendedTransition Y h (Y.process s w) {⊤} ≤ ENNReal.ofReal ((a : ℝ) * c h) := by
    let m := Y.process s w
    have hm : m ≤ (a : Mass) := hw
    have hmT : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hm
    have hmA : m.toNNReal ≤ a := by
      exact ENNReal.coe_le_coe.mp (by simpa only [ENNReal.coe_toNNReal hmT] using hm)
    letI : IsProbabilityMeasure (Y.law m.toNNReal) := Y.probability m.toNNReal
    have hB : MeasurableSet {w' | Y.process h w' ≠ ⊤} :=
      (Y.measurable_coordinate h (measurableSet_singleton ⊤)).compl
    have hL := hLap m.toNNReal h 0
    rw [Kyprianou.Ch10.Grey.finite_population_probability_is_zero_laplace] at hL
    have hEvent : {w' | Y.process h w' = ⊤} = {w' | Y.process h w' ≠ ⊤}ᶜ := by ext w'; simp
    rw [extendedTransition,if_neg hmT,transition,Measure.map_apply
      (Y.measurable_coordinate h) (measurableSet_singleton ⊤)]
    change Y.law m.toNNReal {w' | Y.process h w' = ⊤} ≤ _
    rw [hEvent,measure_compl hB (measure_ne_top _ _),measure_univ,hL]
    have hU : (↑(u (h : ℝ) 0).toNNReal : ℝ) = c h :=
      Real.coe_toNNReal _ (hc h h.coe_nonneg)
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,hU]
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hh := Real.add_one_le_exp (-(c h * (m.toNNReal : ℝ)))
    have hh' : c h * (m.toNNReal : ℝ) ≤ c h * (a : ℝ) :=
      mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hmA) (hc h h.coe_nonneg)
    nlinarith
  have hh : ∀ᵐ w ∂μ.restrict A,
      extendedTransition Y h (Y.process s w) {⊤} ≤ ENNReal.ofReal ((a : ℝ) * c h) := by
    filter_upwards [ae_restrict_mem hA] with w hw
    exact H w hw
  refine (lintegral_mono_ae hh).trans ?_
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact mul_le_of_le_one_right' ((measure_mono (subset_univ A)).trans_eq measure_univ)

