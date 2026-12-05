-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.postStopOccupationAtNormalizedDiscountClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:35:01.328248+00:00
-- url     : https://prove2.me/submissions/3a85a5ff-8288-47d8-a98b-77bf7af338a1

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_0a.hex_3f.Thm_Kyprianou_Ch08_StageB_translateDiscountedPositiveTimeIntegralV1
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (q : ℝ)
    (hν : ∀ g : ℝ≥0 → ℝ≥0∞, Measurable g →
      (∫⁻ t, g t ∂ν) = ENNReal.ofReal q * ∫⁻ t : ℝ≥0,
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * g t ∂positiveTimeLebesgue)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ)
    (Y Z : ℝ≥0 → Ω → E) (hY : Measurable (Function.uncurry Y))
    (A : Set E) (hA : MeasurableSet A)
    (hPost : ∀ᵐ ω ∂P,
      Measurable (fun s => Z s ω) ∧
        ∀ r : ℝ≥0, τ ω = (r : WithTop ℝ≥0) → ∀ s, Y (r+s) ω = Z s ω) :
    (∫⁻ t, P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} ∂ν) =
      ∫⁻ ω, ENNReal.ofReal (discountedAt q (τ ω)) * ν {s | Z s ω ∈ A} ∂P := by
  classical
  let J : Set (ℝ≥0 × Ω) := {p | τ p.2 ≤ (p.1 : WithTop ℝ≥0) ∧ Y p.1 p.2 ∈ A}
  have hJ : MeasurableSet J :=
    (measurableSet_le (hτ.comp measurable_snd) (WithTop.measurable_coe.comp measurable_fst)).inter
      (hY hA)
  let K : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => J.indicator 1 (t,ω)
  have hK : Measurable (Function.uncurry K) := measurable_const.indicator hJ
  have hKT (t : ℝ≥0) : (∫⁻ ω, K t ω ∂P) =
      P {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} := by
    have ht : MeasurableSet {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ Y t ω ∈ A} :=
      hJ.preimage (measurable_const.prodMk measurable_id)
    exact lintegral_indicator_one ht
  simp_rw [← hKT]
  rw [lintegral_lintegral_swap hK.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hPost] with ω hω
  let D (s : ℝ≥0) : ℝ≥0∞ := {s | Z s ω ∈ A}.indicator 1 s
  have hDS : MeasurableSet {s | Z s ω ∈ A} := hω.1 hA
  have hDm : Measurable D := measurable_const.indicator hDS
  have hD : (∫⁻ s, D s ∂ν) = ν {s | Z s ω ∈ A} := lintegral_indicator_one hDS
  have hKm : Measurable (fun t => K t ω) := hK.comp (measurable_id.prodMk measurable_const)
  rcases eq_or_ne (τ ω) ⊤ with ht | ht
  · have hZero : (fun t => K t ω) = 0 := by
      funext t
      have hn : ¬ τ ω ≤ (t : WithTop ℝ≥0) := by
        rw [ht, top_le_iff]
        exact WithTop.coe_ne_top
      change J.indicator (1 : (ℝ≥0 × Ω) → ℝ≥0∞) (t, ω) = 0
      exact indicator_of_notMem (show (t, ω) ∉ J from fun h => hn h.1) _
    rw [hZero, ht]
    change (∫⁻ _ : ℝ≥0, (0 : ℝ≥0∞) ∂ν) = _
    simp [discountedAt]
  · let r : ℝ≥0 := (τ ω).untopD 0
    have hr : τ ω = (r : WithTop ℝ≥0) := by
      dsimp [r]
      generalize τ ω = z at ht ⊢
      cases z
      · exact (ht rfl).elim
      · rfl
    have hRep (t : ℝ≥0) : K t ω = if r ≤ t then D (t-r) else 0 := by
      by_cases hrt : r ≤ t
      · have heq : r+(t-r) = t := add_tsub_cancel_of_le hrt
        have hy : Y t ω = Z (t-r) ω := by simpa only [heq] using hω.2 r hr (t-r)
        simp only [K, D, J, indicator_apply, mem_ofPred_eq, hr, WithTop.coe_le_coe,
          hrt, true_and, hy, if_true, Pi.one_apply]
      · simp only [K, J, indicator_apply, mem_ofPred_eq, hr, WithTop.coe_le_coe, hrt,
          false_and, if_false]
    have hL :
        (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * K t ω ∂positiveTimeLebesgue) =
        ENNReal.ofReal (Real.exp (-q * (r : ℝ))) *
          (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * D t ∂positiveTimeLebesgue) := by
      rw [← translateDiscountedPositiveTimeIntegralV1 q r D hDm]
      apply lintegral_congr
      intro t
      rw [hRep]
      split_ifs <;> simp
    rw [hν _ hKm, hL, hr]
    change ENNReal.ofReal q * (ENNReal.ofReal (Real.exp (-q * (r : ℝ))) *
      (∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-q * (t : ℝ))) * D t ∂positiveTimeLebesgue)) =
      ENNReal.ofReal (Real.exp (-q * (r : ℝ))) * ν {s | Z s ω ∈ A}
    rw [← hD, hν D hDm]
    ac_rfl
