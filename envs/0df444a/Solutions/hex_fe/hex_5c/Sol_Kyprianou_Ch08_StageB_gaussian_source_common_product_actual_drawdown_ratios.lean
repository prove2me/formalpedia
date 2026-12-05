-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gaussian_source_common_product_actual_drawdown_ratios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:10:15.803139+00:00
-- url     : https://prove2.me/submissions/67b2afcf-875c-4ec0-8e1c-8cda848841f4

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Theorems.hex_c5.hex_0b.Thm_Kyprianou_Ch06_real_levy_triplet_left_limits_on_independent_product
import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_d7.hex_ec.Thm_realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1
import Theorems.hex_38.hex_13.Thm_Kyprianou_Ch06_WorkerA_positiveRegularityGaussian
import Theorems.hex_52.hex_47.Thm_Kyprianou_Ch06_compoundPoissonOpenUpperEntranceIsIrregularV1
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_d4.hex_a6.Thm_Kyprianou_Ch06_wienerHopfActualLadderRatiosV2
import Theorems.hex_db.hex_a1.Thm_Kyprianou_Ch08_StageB_unit_exponential_product_calendar_clock

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
open Kyprianou.Ch06 Kyprianou.Ch05 Kyprianou.Ch08.StageB

/-- Keep the actual descending local time fixed while varying the
independent exponential calendar rate on one completed product space. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X XL : ℝ≥0 → Ω → ℝ) (b : ℝ) (σ₂ : ℝ≥0) (ν : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b σ₂ ν)
    (hLeft : IsLeftLimitVersion P X XL) (hσ : 0 < σ₂) :
    let Q := P.prod (expMeasure 1)
    let B := NullMeasurableSpace (Ω × ℝ) Q
    let Y : ℝ≥0 → B → ℝ := fun t z => X t z.1
    ∃ (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace B))
        (L : ℝ≥0 → B → ℝ≥0) (kd : ℂ → ℂ → ℂ),
      Kyprianou.Ch03.IsCompletedNaturalFiltration Q.completion
        (fun t z => if t = 0 then 0 else Y t z) F ∧
      IsAdmissibleLocalTimeAtMaximum Q.completion (fun t => F t) (fun t z => -Y t z) L ∧
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : ℝ≥0,
        (∫ z, let t := inverseLocalTime L r z
          if t = ⊤ then (0 : ℂ) else
            Complex.exp (-a * (↑(((t.untopD 0) : ℝ≥0) : ℝ) : ℂ) -
              b * (↑(runningMaximum (fun s w => -Y s w) (t.untopD 0) z) : ℂ))
          ∂Q.completion) = Complex.exp (-(↑(r : ℝ) : ℂ) * kd a b)) ∧
      ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} ∧
      (∀ a : ℂ, 0 ≤ a.re → DifferentiableOn ℂ (kd a) {b | 0 < b.re}) ∧
      ∀ (p β : ℝ), 0 < p → 0 ≤ β →
        let e : B → ℝ≥0 := fun z => (z.2 / p).toNNReal
        kd (p : ℂ) (β : ℂ) ≠ 0 ∧
        (∫ z, Complex.exp ((β : ℂ) * (↑(Y (e z) z - runningMaximum Y (e z) z) : ℂ))
          ∂Q.completion) = kd (p : ℂ) 0 / kd (p : ℂ) (β : ℂ) := by
  haveI hExp : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  let Q := P.prod (expMeasure 1)
  let B := NullMeasurableSpace (Ω × ℝ) Q
  let Y : ℝ≥0 → B → ℝ := fun t z => X t z.1
  let YL : ℝ≥0 → B → ℝ := fun t z => XL t z.1
  let R : Measure B := Q.completion
  haveI hRprob : IsProbabilityMeasure R := ⟨(Measure.completion_apply Q univ).trans measure_univ⟩
  haveI hRcomplete : R.IsComplete := inferInstance
  obtain ⟨hpX, hpT, hpLeft⟩ := real_levy_triplet_left_limits_on_independent_product
    P (expMeasure 1) X XL b σ₂ ν hX hT hLeft
  obtain ⟨hY, hYt, hYL⟩ := realLevyTripletAndLeftVersionPreservedByCompletionV1
    Q (fun t z => X t z.1) (fun t z => XL t z.1) b σ₂ ν hpX hpT hpLeft
  have hNC : ¬ IsCompoundPoissonProcess R Y := by
    intro hCP
    have hg := Kyprianou.Ch06.WorkerA.positiveRegularityGaussian R Y hY b σ₂ ν hYt hσ
    have hi := compoundPoissonOpenUpperEntranceIsIrregularV1 R Y hY hCP
    change R {w | firstEntranceTime Y 0 (Ioi 0) w = 0} = 1 at hg
    change R {w | firstEntranceTime Y 0 (Ioi 0) w = 0} = 0 at hi
    exact one_ne_zero (hg.symm.trans hi)
  have hU : ¬ (σ₂ = 0 ∧
      (∫⁻ z : ℝ in {z | |z| < 1}, ENNReal.ofReal |z| ∂ν) < ⊤) :=
    fun h => hσ.ne' h.1
  obtain ⟨_, _, F, Lu, Ld, hF, hLu, hLd⟩ :=
    realLevyUnboundedVariationHasCommonClosedRegularLocalTimesV1 R Y b σ₂ ν hY hNC hYt hU
  have hYneg := Kyprianou.Ch07.realLevyProcessNegation R Y hY
  obtain ⟨ku, hKu, hConU, hHolU⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 R (fun t => F t) Y Lu hY hLu
  obtain ⟨kd, hKd, hConD, hHolD⟩ :=
    actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1 R (fun t => F t)
      (fun t z => -Y t z) Ld hYneg hLd
  let Ψ : ℝ → ℂ := fun θ => -
    (Complex.I * (↑(b * θ) : ℂ) - ((↑(((σ₂ : ℝ) * θ^2) / 2 : ℝ) : ℂ)) +
        ∫ x, (Complex.exp (Complex.I * (↑(θ * x) : ℂ)) - 1 -
          (if |x| < 1 then Complex.I * (↑(θ * x) : ℂ) else 0)) ∂ν)
  have hΨ (t : ℝ≥0) (θ : ℝ) :
      (∫ z, Complex.exp (Complex.I * (↑(θ * Y t z) : ℂ)) ∂ R) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ θ) := by
    simpa only [Ψ, neg_mul_neg] using hYt.2.2.2 t θ
  have hKU (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : ℝ≥0) :
      (∫ z, let t := inverseLocalTime Lu r z
        if t = ⊤ then (0 : ℂ) else
          Complex.exp (-a * (↑(((t.untopD 0) : ℝ≥0) : ℝ) : ℂ) -
            b * (↑(runningMaximum Y (t.untopD 0) z) : ℂ))
        ∂ R) = Complex.exp (-(↑(r : ℝ) : ℂ) * ku a b) := by
    simpa only [neg_add_rev, neg_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hKu a b ha hb r
  have hKD (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : ℝ≥0) :
      (∫ z, let t := inverseLocalTime Ld r z
        if t = ⊤ then (0 : ℂ) else
          Complex.exp (-a * (↑(((t.untopD 0) : ℝ≥0) : ℝ) : ℂ) -
            b * (↑(runningMaximum (fun s w => -Y s w) (t.untopD 0) z) : ℂ))
        ∂ R) = Complex.exp (-(↑(r : ℝ) : ℂ) * kd a b) := by
    simpa only [neg_add_rev, neg_mul, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hKd a b ha hb r
  refine ⟨F, Ld, kd, hF, hLd, hKD, hConD, hHolD, ?_⟩
  intro p β hp hβ
  let e : B → ℝ≥0 := fun z => (z.2 / p).toNNReal
  obtain ⟨he, hEs, hEi⟩ := unit_exponential_product_calendar_clock P X hX.1 p hp
  have he' : Measurable e := he.nullMeasurable
  have hEs' (t : ℝ≥0) :
      R {z | t < e z} = ENNReal.ofReal (Real.exp (-p * (t : ℝ))) := by
    rw [show R {z | t < e z} = Q {z | t < e z} from Measure.completion_apply Q _]
    exact hEs t
  have hEi' (m : ℕ) (times : Fin m → ℝ≥0) (A : Fin m → Set ℝ) (S : Set ℝ≥0)
      (hA : ∀ i, MeasurableSet (A i)) (hS : MeasurableSet S) :
      R {z | e z ∈ S ∧ ∀ i, Y (times i) z ∈ A i} =
        R {z | e z ∈ S} * R {z | ∀ i, Y (times i) z ∈ A i} := by
    rw [show R {z | e z ∈ S ∧ ∀ i, Y (times i) z ∈ A i} =
      Q {z | e z ∈ S ∧ ∀ i, Y (times i) z ∈ A i} from Measure.completion_apply Q _,
      show R {z | e z ∈ S} = Q {z | e z ∈ S} from Measure.completion_apply Q _,
      show R {z | ∀ i, Y (times i) z ∈ A i} =
        Q {z | ∀ i, Y (times i) z ∈ A i} from Measure.completion_apply Q _]
    exact hEi m times A S hA hS
  have hr := wienerHopfActualLadderRatiosV2 R Y (fun t => F t) Lu Ld e p Ψ ku kd
    hp hY hNC hLu hLd he' hEs' hEi' hΨ hKU hKD
    (fun a ha => hHolU a ha.le) (fun a ha => hHolD a ha.le) hConU hConD
  obtain ⟨_, hNZ, _, hPay⟩ := hr 0 (β : ℂ) (by simp) (by simpa using hβ)
  exact ⟨by simpa using hNZ, by simpa using hPay⟩
