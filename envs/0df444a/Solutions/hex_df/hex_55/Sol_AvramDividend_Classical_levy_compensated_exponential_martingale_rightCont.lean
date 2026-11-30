-- Prove2me | solution 1 for AvramDividend.Classical.levy_compensated_exponential_martingale_rightCont
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:06:36.808128+00:00
-- url     : https://prove2.me/submissions/f40886b3-a0fe-4111-ad42-62e30b2b01dd

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Martingale.Basic
import Theorems.hex_bb.hex_1d.Thm_AvramDividend_Classical_levy_compensated_exponential_adapted
import Theorems.hex_dd.hex_77.Thm_AvramDividend_Classical_levy_compensated_exponential_integrable
import Theorems.hex_af.hex_71.Thm_AvramDividend_Classical_levy_compensated_future_increment_integrable
import Theorems.hex_73.hex_15.Thm_AvramDividend_Classical_avram_wave6_03_original_rightCont_stopped_compensated_exponential_unit_condExp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (θ : ℝ) (hθ : 0 ≤ θ) :
    Martingale (fun t ω =>
      Real.exp (θ * X.X t ω - (t : ℝ) * X.ψ θ)) F.rightCont P := by
  letI : IsProbabilityMeasure P := X.isProbability
  let Z : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp (θ * X.X t ω - (t : ℝ) * X.ψ θ)
  change Martingale Z F.rightCont P
  have hZ (t : ℝ≥0) : Measurable[F.rightCont t] (Z t) :=
    (levy_compensated_exponential_adapted X θ t).mono (F.le_rightCont t) le_rfl
  constructor
  · intro t
    exact (hZ t).stronglyMeasurable
  · intro s t hst
    let f := Z s
    let g : Ω → ℝ := fun ω =>
      Real.exp (θ * (X.X t ω - X.X s ω) -
        ((t - s : ℝ≥0) : ℝ) * X.ψ θ)
    have hfm : StronglyMeasurable[F.rightCont s] f := (hZ s).stronglyMeasurable
    have hgm : Integrable g P :=
      levy_compensated_future_increment_integrable X s t hst θ hθ
    have hfactor : (fun ω => f ω * g ω) = Z t := by
      funext ω
      dsimp [f, g, Z]
      rw [← Real.exp_add, NNReal.coe_sub hst]
      congr 1
      ring
    have hproduct : Integrable (fun ω => f ω * g ω) P := by
      rw [hfactor]
      exact levy_compensated_exponential_integrable X t θ hθ
    have hτ (u : ℝ≥0) :
        MeasurableSet[F.rightCont u] {ω : Ω | (fun _ : Ω => s) ω ≤ u} :=
      MeasurableSet.const _
    have hfut := (avram_wave6_03_original_rightCont_stopped_compensated_exponential_unit_condExp
      X (fun _ => s) hτ s (fun _ => le_rfl) (t - s) θ hθ).2
    have hspace :
        (isStoppingTime_withTop_of_le_events (fun _ : Ω => s) hτ).measurableSpace =
          F.rightCont s := by
      exact IsStoppingTime.measurableSpace_const F.rightCont s
    rw [hspace] at hfut
    have hfuture : P[g | F.rightCont s] =ᵐ[P] (fun _ => (1 : ℝ)) := by
      simpa only [g, add_tsub_cancel_of_le hst] using hfut
    have hpull := condExp_mul_of_aestronglyMeasurable_left
      hfm.aestronglyMeasurable hproduct hgm
    change P[(fun ω => f ω * g ω) | F.rightCont s] =ᵐ[P]
      (fun ω => f ω * P[g | F.rightCont s] ω) at hpull
    have hcombined : P[(fun ω => f ω * g ω) | F.rightCont s] =ᵐ[P] f := by
      filter_upwards [hpull, hfuture] with ω hp hfg
      simpa only [hfg, mul_one] using hp
    rw [hfactor] at hcombined
    exact hcombined
