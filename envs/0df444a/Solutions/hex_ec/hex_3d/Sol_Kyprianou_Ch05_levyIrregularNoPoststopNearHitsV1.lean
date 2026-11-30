-- Prove2me | solution 1 for Kyprianou.Ch05.levyIrregularNoPoststopNearHitsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:34:50.688378+00:00
-- url     : https://prove2.me/submissions/497a2d69-e2fc-4014-894e-f1fcaa89ed29

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Map
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_e9.hex_1e.Thm_Kyprianou_Ch02_aemeasurableWholePathOfIsLevyProcessV1
import Theorems.hex_31.hex_28.Thm_Kyprianou_Ch05_jointRationalDelayedHitApproxMeasurableV1
import Theorems.hex_f7.hex_c0.Thm_Kyprianou_Ch05_levyRationalPayoffAtStopV1
import Theorems.hex_32.hex_a5.Thm_Kyprianou_Ch05_countableDiscountedClockEqOneV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Strong Markov transfers the null immediate-hit event for an irregular
countable level set to the shifted future at a zero-valued finite stop. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) :
    ∀ᵐ w ∂P, τ w ≠ ⊤ → X ((τ w).untopD 0) w = 0 →
      ¬ (∀ ε : ℝ≥0, 0 < ε → ∃ j : ℕ, ∃ u : ℝ≥0,
        0 < u ∧ u < ε ∧ X ((τ w).untopD 0 + u) w = y j) := by
  let B : Set Ω := {w | τ w ≠ ⊤}
  let μ := P.restrict B
  let s : Ω → ℝ≥0 := fun w => (τ w).untopD 0
  let Y : Ω → ℝ≥0 → ℝ := fun w u => X (s w + u) w - X (s w) w
  let ν := P.map (fun w u => X u w)
  let A : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    ⨅ j : ℕ, ⨆ n : ℕ, ⨅ q : ℚ,
      if 1 / ((j : ℝ≥0) + 1) ≤ Real.toNNReal q ∧
        |p.2 (Real.toNNReal q) - p.1| < 1 / ((n : ℝ) + 1)
      then (Real.toNNReal q : ℝ≥0∞) else ⊤
  let G : ℝ × (ℝ≥0 → ℝ) → ℝ≥0∞ := fun p =>
    if A p = ⊤ then 0 else ENNReal.ofReal (Real.exp (-(A p).toReal))
  let C : Set (ℝ≥0 → ℝ) := {f | (⨆ j : ℕ, G (y j, f)) = 1}
  have hA : Measurable A := Kyprianou.Ch05.jointRationalDelayedHitApproxMeasurableV1
  have hG : Measurable G := Measurable.ite (hA (measurableSet_singleton ⊤)) measurable_const
    (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_neg.comp (ENNReal.measurable_toReal.comp hA))))
  have hC : MeasurableSet C := (Measurable.iSup
    (fun j => hG.comp (measurable_prodMk_left (x := y j)))) (measurableSet_singleton 1)
  have h0 (j : ℕ) := Kyprianou.Ch05.levyRationalPayoffAtStopV1 P F X hX hF
    (fun _ => (0 : WithTop ℝ≥0)) (isStoppingTime_const F (0 : ℝ≥0)) (y j)
  have hbase : ν C = 0 := by
    rw [show ν C = P ((fun w u => X u w) ⁻¹' C) from
      Measure.map_apply_of_aemeasurable
        (Kyprianou.Ch02.aemeasurableWholePathOfIsLevyProcessV1 P X hX) hC]
    rw [← hirreg]
    apply measure_congr
    filter_upwards [ae_all_iff.2 h0] with w hw
    apply propext
    change (⨆ j, G (y j, fun t => X t w)) = 1 ↔
      (⨅ j, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0
    have he (j : ℕ) : G (y j, fun t => X t w) =
        ⨆ t : Ioi (0 : ℝ≥0), if X t w = y j then
          ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 := by
      have hz0 : X 0 w = 0 := by simp [hX.start_zero]
      have hh := hw j (by exact WithTop.coe_ne_top)
      have h00 : (0 : WithTop ℝ≥0).untopD 0 = 0 := rfl
      simp only [h00, hz0, zero_add, sub_zero] at hh
      exact hh
    simp only [he, Kyprianou.Ch03.firstHittingTime, mem_singleton_iff]
    exact Kyprianou.Ch05.countableDiscountedClockEqOneV1 (fun t => X t w) y
  have hs (w : Ω) (hw : τ w ≠ ⊤) : τ w = (s w : WithTop ℝ≥0) := by
    cases h : τ w with
    | top => exact (hw h).elim
    | coe t =>
      change (t : WithTop ℝ≥0) = (((τ w).untopD 0 : ℝ≥0) : WithTop ℝ≥0)
      rw [h]
      rfl
  have hmark := Kyprianou.Ch03.strongMarkovExtendedRestrictedPathV1 P F X hX hF
    (Kyprianou.Ch03.strongMarkovDeterministicRestrictedPathV1 P F X hX hF)
    τ hτ s hs
  have hY : AEMeasurable Y μ := hmark.1
  have hLaw : Measure.map Y μ = P B • ν := by
    have h := hmark.2 univ (fun t => by simpa using hτ t)
    simpa only [univ_inter] using h
  have hnull : μ (Y ⁻¹' C) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hY hC, hLaw, Measure.smul_apply, hbase, smul_zero]
  have hB : MeasurableSet B := hτ.measurableSet_eq_top.compl
  have havoid : ∀ᵐ w ∂P, w ∈ B → Y w ∉ C := by
    apply (ae_restrict_iff' hB).1
    apply ae_iff.mpr
    simp only [not_not]
    change μ (Y ⁻¹' C) = 0
    exact hnull
  have hpost (j : ℕ) := Kyprianou.Ch05.levyRationalPayoffAtStopV1 P F X hX hF τ hτ (y j)
  filter_upwards [havoid, ae_all_iff.2 hpost] with w hw hp hfin hz hnear
  apply hw hfin
  change (⨆ j, G (y j, Y w)) = 1
  have he (j : ℕ) : G (y j, Y w) =
      ⨆ u : Ioi (0 : ℝ≥0), if X (s w + (u : ℝ≥0)) w = y j then
        ENNReal.ofReal (Real.exp (-((u : ℝ≥0) : ℝ))) else 0 := by
    have hh := hp j hfin
    simpa only [s, hz, sub_zero, G, A, Y] using hh
  simp only [he]
  apply (Kyprianou.Ch05.countableDiscountedClockEqOneV1
    (fun u => X (s w + u) w) y).mpr
  apply le_antisymm _ bot_le
  by_contra hn
  have hpos : 0 < (⨅ j : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
    {t | 0 < t ∧ X (s w + t) w = y j})) := lt_of_not_ge hn
  obtain ⟨ε, hε, hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hpos
  obtain ⟨j,u,hu,hue,hval⟩ := hnear ε (ENNReal.coe_pos.mp hε)
  let S (i : ℕ) : Set (WithTop ℝ≥0) :=
    (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ X (s w + t) w = y i}
  have hm : (u : WithTop ℝ≥0) ∈ S j := ⟨u, ⟨hu,hval⟩, rfl⟩
  have hle : (⨅ i, sInf (S i)) ≤ (u : WithTop ℝ≥0) :=
    (iInf_le (fun i => sInf (S i)) j).trans (sInf_le hm)
  exact (not_lt_of_ge hle) (lt_trans (WithTop.coe_lt_coe.mpr hue) hlt)
