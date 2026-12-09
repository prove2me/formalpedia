-- Prove2me | solution 1 for Noba2021.Bridges.cashHorizonMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:05:27.012719+00:00
-- url     : https://prove2.me/submissions/5f95d8aa-93a6-464b-8816-70bf5fa5e6c8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_1c.hex_89.Thm_Noba2021_Bridges_policyRegulatorStieltjes
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (A : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (hm : ∀ t, Measurable (A t))
    (hreg : ∀ᵐ ω ∂P, Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t)
    (T : ℝ) (q : ℝ) :
    AEMeasurable (fun ω => ∫⁻ t in Iic T, ENNReal.ofReal (Real.exp (-q*t))
      ∂(pathMeasure (fun s => A s ω))) P := by
  classical
  obtain ⟨N,hNsub,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hreg)
  let Z (t : ℝ≥0) (ω : Ω) := if ω ∈ N then 0 else A t ω
  have hZ (ω : Ω) : Monotone (fun t => Z t ω) ∧ 0 ≤ Z 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => Z s ω) (Ici t) t := by
    by_cases h : ω ∈ N
    · simpa [Z,h] using
        (show Monotone (fun _ : ℝ≥0 => (0:ℝ)) ∧ (0:ℝ) ≤ 0 ∧
          ∀ t : ℝ≥0, ContinuousWithinAt (fun _ : ℝ≥0 => (0:ℝ)) (Ici t) t from
          ⟨monotone_const,le_rfl,fun _ => continuousWithinAt_const⟩)
    · have hgood : Monotone (fun t => A t ω) ∧ 0 ≤ A 0 ω ∧
          ∀ t, ContinuousWithinAt (fun s => A s ω) (Ici t) t := by
        by_contra hb
        exact h (hNsub hb)
      simpa [Z,h] using hgood
  let μ (ω : Ω) := (pathMeasure (fun t => Z t ω)).restrict (Iic T)
  have hc (ω : Ω) (b : ℝ) : pathMeasure (fun t => Z t ω) (Iic b) =
      ENNReal.ofReal (if b < 0 then 0 else Z b.toNNReal ω) := by
    obtain ⟨S,hS0,hS,hSm⟩ := Noba2021.Bridges.policyRegulatorStieltjes
      (fun t => Z t ω) (hZ ω).1 (hZ ω).2.1 (hZ ω).2.2
    have hlim : Tendsto S atBot (𝓝 0) := by
      exact tendsto_const_nhds.congr' ((eventually_lt_atBot (0:ℝ)).mono
        (fun t ht => (hS0 t ht).symm))
    rw [← hSm, S.measure_Iic hlim, sub_zero]
    by_cases hb : b < 0
    · rw [if_pos hb,hS0 b hb]
    · rw [if_neg hb, ← hS b.toNNReal, Real.coe_toNNReal b (le_of_not_gt hb)]
  have he (ω : Ω) (b : ℝ) : μ ω (Iic b) =
      ENNReal.ofReal (if min b T < 0 then 0 else Z (min b T).toNNReal ω) := by
    simp only [μ,Measure.restrict_apply measurableSet_Iic]
    rw [show Iic b ∩ Iic T = Iic (min b T) from by ext t; simp [le_min_iff]]
    exact hc ω _
  have hu (ω : Ω) : μ ω univ = ENNReal.ofReal (if T < 0 then 0 else Z T.toNNReal ω) := by
    simp only [μ,Measure.restrict_apply_univ]
    exact hc ω T
  have hzmeas (b : ℝ) : Measurable (fun ω => ENNReal.ofReal (if b < 0 then 0 else Z b.toNNReal ω)) := by
    by_cases hb : b < 0
    · simpa only [if_pos hb] using (measurable_const (a := ENNReal.ofReal (0:ℝ)) :
          Measurable (fun _ : Ω => ENNReal.ofReal (0:ℝ)))
    · simp only [if_neg hb]
      exact (Measurable.ite hNm measurable_const (hm _)).ennreal_ofReal
  letI : ∀ ω, IsFiniteMeasure (μ ω) := fun ω => ⟨by rw [hu]; exact ENNReal.ofReal_lt_top⟩
  have hμ : Measurable μ := by
    apply Measurable.measure_of_isPiSystem (borel_eq_generateFrom_Iic ℝ) isPiSystem_Iic
    · rintro _ ⟨b,rfl⟩
      simpa only [he] using hzmeas (min b T)
    · simpa only [hu] using hzmeas T
  have hf : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q*t))) := by fun_prop
  refine ((Measure.measurable_lintegral hf).comp hμ).aemeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNz] with ω ho
  change (∫⁻ t, _ ∂(μ ω)) = _
  have heq : (fun t => Z t ω) = (fun t => A t ω) := funext fun _ => if_neg ho
  unfold μ
  rw [heq]
