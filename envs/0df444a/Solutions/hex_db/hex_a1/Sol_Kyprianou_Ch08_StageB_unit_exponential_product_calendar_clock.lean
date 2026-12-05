-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.unit_exponential_product_calendar_clock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:58:57.383865+00:00
-- url     : https://prove2.me/submissions/d64c13cb-d0ae-4e71-afa9-f686390308d1

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- One independent exponential observation provides all calendar
rates on the same probability space and is independent of the finite
dimensional tests of the lifted process at every positive rate. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (p : ℝ) (hp : 0 < p) :
    let Q := P.prod (expMeasure 1)
    let e : Ω × ℝ → ℝ≥0 := fun z => (z.2 / p).toNNReal
    Measurable e ∧
    (∀ t : ℝ≥0, Q {z | t < e z} = ENNReal.ofReal (Real.exp (-p * (t : ℝ)))) ∧
    (∀ (m : ℕ) (times : Fin m → ℝ≥0) (A : Fin m → Set ℝ) (B : Set ℝ≥0),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      Q {z | e z ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} =
        Q {z | e z ∈ B} * Q {z | ∀ i, X (times i) z.1 ∈ A i}) := by
  let Q := expMeasure 1
  let e : ℝ → ℝ≥0 := fun t => (t / p).toNNReal
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_expMeasure zero_lt_one
  have he : Measurable e := by dsimp [e]; fun_prop
  refine ⟨he.comp measurable_snd, ?_, ?_⟩
  · intro t
    let a : ℝ := p * (t : ℝ)
    have ha : 0 ≤ a := mul_nonneg hp.le t.coe_nonneg
    have hs : {z : Ω × ℝ | t < e z.2} = univ ×ˢ Ioi a := by
      ext z
      simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_Ioi, e, a,
        Real.lt_toNNReal_iff_coe_lt, lt_div_iff₀ hp, mul_comm p (t : ℝ)]
    change P.prod Q {z : Ω × ℝ | t < e z.2} = _
    rw [hs, Measure.prod_prod, measure_univ, one_mul]
    have hsum := probReal_add_probReal_compl (μ := Q) (measurableSet_Iic (a := a))
    rw [← cdf_eq_real, show Q = expMeasure 1 from rfl, cdf_expMeasure_eq zero_lt_one,
      if_pos ha, one_mul, compl_Iic] at hsum
    have hQ : (Q (Ioi a)).toReal = Real.exp (-a) := by
      change Q.real (Ioi a) = Real.exp (-a)
      change 1 - Real.exp (-a) + Q.real (Ioi a) = 1 at hsum
      linarith
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le, a, neg_mul] using hQ
  · intro m times A B hA hB
    let S : Set Ω := {w | ∀ i, X (times i) w ∈ A i}
    let C : Set ℝ := e ⁻¹' B
    have s1 : {z : Ω × ℝ | e z.2 ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} = S ×ˢ C := by
      ext z; simp [S, C, and_comm]
    have s2 : {z : Ω × ℝ | e z.2 ∈ B} = univ ×ˢ C := by ext z; simp [C]
    have s3 : {z : Ω × ℝ | ∀ i, X (times i) z.1 ∈ A i} = S ×ˢ univ := by ext z; simp [S]
    change P.prod Q {z : Ω × ℝ | e z.2 ∈ B ∧ ∀ i, X (times i) z.1 ∈ A i} =
      P.prod Q {z : Ω × ℝ | e z.2 ∈ B} * P.prod Q {z : Ω × ℝ | ∀ i, X (times i) z.1 ∈ A i}
    rw [s1, s2, s3]
    simp [Measure.prod_prod, mul_comm]
