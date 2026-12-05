-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.real_drawdown_ratio_from_completed_common_product
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:11:01.986006+00:00
-- url     : https://prove2.me/submissions/8c52b851-ce40-44f8-b77b-17dc0f2ab13e

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_ec.hex_fe.Thm_AvramDividend_Classical_levy_runningSup_joint_time_path_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Theorems.hex_cd.hex_e4.Thm_Kyprianou_Ch08_StageB_unit_exponential_calendar_product_measure

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch08.StageB AvramDividend.Classical

/-- Convert the complex descending Wiener--Hopf ratio on the completed
common product into the exact real terminal-drawdown MGF identity. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (A : SpectrallyNegativeLevy P F)
    (X : ℝ≥0 → Ω → ℝ) (hpX : ∀ᵐ ω ∂P, ∀ t, X t ω = A.X t ω)
    (p β : ℝ) (hp : 0 < p)
    (kzero kβ : ℂ) (hkβ : kβ ≠ 0)
    (hr : let Q := P.prod (expMeasure 1)
      let C := NullMeasurableSpace (Ω × ℝ) Q
      let Y : ℝ≥0 → C → ℝ := fun t z => X t z.1
      let e : C → ℝ≥0 := fun z => (z.2 / p).toNNReal
      (∫ z, Complex.exp ((β : ℂ) * (↑(Y (e z) z - runningMaximum Y (e z) z) : ℂ))
        ∂Q.completion) = kzero / kβ) :
    mgf (fun z : Ω × ℝ =>
      -(AvramDividend.Classical.runningSup A z.2.toNNReal z.1 - A.X z.2.toNNReal z.1))
      (P.prod (expMeasure p)) β * kβ.re = kzero.re := by
  let Q := P.prod (expMeasure 1)
  let C := NullMeasurableSpace (Ω × ℝ) Q
  let Y : ℝ≥0 → C → ℝ := fun t z => X t z.1
  let e : C → ℝ≥0 := fun z => (z.2 / p).toNNReal
  let g : C → Ω × ℝ := fun z => (z.1, z.2 / p)
  haveI hpE : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let i : C → Ω × ℝ := fun z => z
  have hi : MeasurePreserving i Q.completion Q := by
    have hm : Measurable i :=
      (measurable_id.nullMeasurable (μ := Q)).measurable'
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    exact Measure.completion_apply Q s
  have hgp : MeasurePreserving g Q.completion (P.prod (expMeasure p)) :=
    (unit_exponential_calendar_product_measure P p hp).comp hi
  have hLift : ∀ᵐ z : C ∂Q.completion, ∀ t, Y t z = A.X t z.1 := by
    change ∀ᵐ z : Ω × ℝ ∂Q, ∀ t, X t z.1 = A.X t z.1
    apply ae_of_ae_map (μ := Q) (f := Prod.fst)
      (p := fun w : Ω => ∀ t, X t w = A.X t w) measurable_fst.aemeasurable
    rwa [(measurePreserving_fst (μ := P) (ν := expMeasure 1)).map_eq]
  let f : Ω × ℝ → ℝ := fun z =>
    Real.exp (β * (-(AvramDividend.Classical.runningSup A z.2.toNNReal z.1 - A.X z.2.toNNReal z.1)))
  have hpZ : Measurable (fun z : Ω × ℝ => (z.2.toNNReal, z.1)) :=
    (measurable_snd.real_toNNReal).prodMk measurable_fst
  have hjS := (levy_runningSup_joint_time_path_measurable A).comp hpZ
  have hjX := (rightContinuous_measurable_sections_joint_evaluation A.X
    (fun t => (A.adapted t).mono (F.le t) le_rfl) A.rightCont).comp hpZ
  have hM : Measurable f :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hjS.sub hjX).neg)
  have hc : (∫ z, Complex.exp ((β : ℂ) * (↑(Y (e z) z - runningMaximum Y (e z) z) : ℂ))
      ∂Q.completion) = Complex.ofReal (∫ z, f z ∂(P.prod (expMeasure p))) := by
    calc
      _ = ∫ z, (f (g z) : ℂ) ∂Q.completion := by
        apply integral_congr_ae
        filter_upwards [hLift] with z hz
        have hS : runningMaximum Y (e z) z = AvramDividend.Classical.runningSup A (e z) z.1 := by
          rw [(runningSup_eq_rawSup_nonneg A (e z) z.1).1]
          unfold runningMaximum
          change sSup ((fun t => Y t z) '' Icc 0 (e z)) =
            sSup (range fun t : Icc (0 : ℝ≥0) (e z) => A.X t.1 z.1)
          apply congrArg sSup
          ext a
          constructor
          · rintro ⟨t, ht, rfl⟩
            exact ⟨⟨t, ht⟩, (hz t).symm⟩
          · rintro ⟨⟨t, ht⟩, rfl⟩
            exact ⟨t, ht, hz t⟩
        rw [hS, hz]
        change _ = (Real.exp (β * (-(AvramDividend.Classical.runningSup A (e z) z.1 - A.X (e z) z.1))) : ℂ)
        rw [Complex.ofReal_exp]
        push_cast
        congr 1
        ring
      _ = ∫ z, (f z : ℂ) ∂(P.prod (expMeasure p)) := by
        have hf : Measurable (fun z => (f z : ℂ)) := Complex.continuous_ofReal.measurable.comp hM
        have hI := integral_map (μ := Q.completion) (φ := g)
          hgp.measurable.aemeasurable (f := fun z => (f z : ℂ)) hf.aestronglyMeasurable
        rw [hgp.map_eq] at hI
        exact hI.symm
      _ = Complex.ofReal (∫ z, f z ∂(P.prod (expMeasure p))) :=
        integral_ofReal (𝕜 := ℂ)
  have hr' : Complex.ofReal (∫ z, f z ∂(P.prod (expMeasure p))) = kzero / kβ :=
    hc.symm.trans hr
  have mix := congrArg Complex.re ((eq_div_iff hkβ).mp hr')
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at mix
  exact mix
