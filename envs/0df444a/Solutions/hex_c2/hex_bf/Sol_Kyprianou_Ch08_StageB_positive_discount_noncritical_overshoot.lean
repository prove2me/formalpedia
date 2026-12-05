-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.positive_discount_noncritical_overshoot
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:59:25.005242+00:00
-- url     : https://prove2.me/submissions/a2bddc8d-5c17-491e-986f-0477def7e45d

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_8f.hex_bf.Thm_Kyprianou_Ch08_StageB_source_positive_esscher_strip
import Theorems.hex_6c.hex_95.Thm_Kyprianou_Ch08_StageB_source_laplace_exponent_real_analytic
import Theorems.hex_4a.hex_7c.Thm_Kyprianou_Ch08_StageB_overshoot_transform_regularity_source
import Theorems.hex_da.hex_11.Thm_Kyprianou_Ch08_StageB_scale_compact_tilt_regularity
import Theorems.hex_55.hex_0b.Thm_Kyprianou_Ch08_StageB_discounted_overshoot_tilt_analytic_continuation
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

/-- For positive calendar discount, the Esscher overshoot transform extends
    throughout the nonnegative tilt halfline, away from the critical ratio. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (x c p : ℝ) (hx : 0 < x) (hc : 0 ≤ c) (hp : 0 < p) (hne : p ≠ ψ c) :
    (∫ w, downEsscherPayoff D.X p c x w ∂P) =
      Real.exp (c*x) * (1+(p-ψ c) * (∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W p y)) -
      ((p-ψ c)/(Phi ψ p-c))*W p x := by
  let φ := Phi ψ p
  have hf : 0 ≤ φ ∧ ψ φ = p :=
    ((sourceUpperPassageTransformV1 Ω P D ψ hψ).1 p hp.le).1.2.1
  have h0 := (hψ 0 1 le_rfl zero_lt_one).2
  have hψ0 : ψ 0 = 0 := by simpa [SpectrallyNegativeModel.toData] using h0
  have hφ : 0 < φ := by
    refine lt_of_le_of_ne hf.1 ?_
    intro hz
    have he := hf.2
    rw [← hz,hψ0] at he
    exact hp.ne' he.symm
  have hBase (b : ℝ) (hb : 0 ≤ b) (hbf : b < φ) :=
    source_positive_esscher_strip Ω P D ψ hψ W hW x b p hx.le hb hp hbf
  rcases eq_or_lt_of_le hc with he|hc0
  · subst c
    exact hBase 0 le_rfl hφ
  let I := fun b : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (-b*y)*W p y
  let L := fun b : ℝ => ∫ w, downEsscherPayoff D.X p b x w ∂P
  have hWmono : Monotone (W p) := by
    intro a b hab
    by_cases ha : 0 ≤ a
    · exact (hW p hp.le).2.2.2.2.1 ha (ha.trans hab) hab
    · rw [(hW p hp.le).2.1 a (lt_of_not_ge ha)]
      exact (hW p hp.le).2.2.1 b
  have hIA : AnalyticOnNhd ℝ I (Ioi 0) :=
    (scale_compact_tilt_regularity (W p) x hx.le hWmono.measurable
      (hW p hp.le).2.2.1 ((hW p hp.le).2.2.2.1.mono (fun _ h => h.1))).1
  have hLA : AnalyticOnNhd ℝ L (Ioi 0) :=
    ((overshoot_transform_regularity_source Ω P D ψ hψ x).1 p hp.le).1
  have hCross := discounted_overshoot_tilt_analytic_continuation L ψ I p φ x (W p x)
    hφ hLA (source_laplace_exponent_real_analytic Ω P D ψ hψ) hIA
    (fun b hb hbf => hBase b hb.le hbf) c hc0
  have hd : φ-c ≠ 0 := by
    intro hd
    apply hne
    have he := sub_eq_zero.mp hd
    exact hf.2.symm.trans (congrArg ψ he)
  let A := Real.exp (c*x) * (1+(p-ψ c)*I c)
  have hv : L c-A = (-(p-ψ c)*W p x)/(φ-c) := by
    apply (eq_div_iff hd).mpr
    change (φ-c)*(L c-A)+(p-ψ c)*W p x = 0 at hCross
    linear_combination hCross
  change L c = A - _
  calc
    L c = A + (L c-A) := by ring
    _ = _ := by rw [hv]; ring
