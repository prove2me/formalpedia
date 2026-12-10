-- Prove2me | solution 1 for Mata2024.Bridges.strictCompetingDiscountContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:00:09.947469+00:00
-- url     : https://prove2.me/submissions/613ad5ee-d902-46e2-8b31-821d872e0f3e

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_df.hex_6a.Thm_Noba2021_Bridges_discountedTwoExitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q x : ℝ) (hq : 0<q) (U D : ℝ→Ω→ℝ≥0∞)
    (hmU : ∀ y,Measurable (U y)) (hmD : ∀ y,Measurable (D y))
    (h : ∀ᵐ ω ∂P,ContinuousAt (fun y => U y ω) x ∧ ContinuousAt (fun y => D y ω) x ∧
      (U x ω = D x ω → U x ω=⊤)) :
    ContinuousAt (fun y => ∫ ω,if U y ω < D y ω then disc q (U y ω) else 0 ∂P) x := by
  let G (y : ℝ) (ω : Ω) := if U y ω < D y ω then disc q (U y ω) else 0
  have hc := Noba2021.Bridges.discountContinuous q hq
  have hm (y : ℝ) : Measurable (G y) := Measurable.ite
    (measurableSet_lt (hmU y) (hmD y)) (hc.measurable.comp (hmU y)) measurable_const
  have hB (t : ℝ≥0∞) := (Noba2021.Bridges.discountedTwoExitOrder q hq.le).2.1 t
  have hg (y : ℝ) (ω : Ω) : ‖G y ω‖ ≤ disc q (U y ω) := by
    unfold G
    by_cases h : U y ω < D y ω
    · rw [if_pos h,Real.norm_of_nonneg (hB _).1]
    · rw [if_neg h,norm_zero]; exact (hB _).1
  change Tendsto (fun y => ∫ ω,G y ω ∂P) (𝓝 x) (𝓝 (∫ ω,G x ω ∂P))
  apply tendsto_integral_filter_of_norm_le_const
    (Eventually.of_forall (fun y => (hm y).aestronglyMeasurable))
    ⟨1,Eventually.of_forall (fun y => ae_of_all _ (fun ω => (hg y ω).trans (hB _).2))⟩
  filter_upwards [h] with ω ho
  have H := (hc.continuousAt (x:=U x ω)).tendsto.comp ho.1.tendsto
  rcases lt_trichotomy (U x ω) (D x ω) with hl|hm|hr
  · have K : ∀ᶠ y in 𝓝 x,U y ω < D y ω := ho.1.tendsto.eventually_lt ho.2.1.tendsto hl
    have H₀ : G x ω=disc q (U x ω) := if_pos hl
    rw [H₀]
    exact H.congr' (K.mono (fun _ h => (if_pos h).symm))
  · have ht := ho.2.2 hm
    have hG : G x ω=0 := by unfold G; rw [if_neg (hm ▸ lt_irrefl _)]
    rw [hG]
    have hH : Tendsto (fun y => disc q (U y ω)) (𝓝 x) (𝓝 0) := by
      change Tendsto (fun y => disc q (U y ω)) (𝓝 x) (𝓝 (disc q (U x ω))) at H
      have htop : disc q (⊤ : ℝ≥0∞)=0 := by
        change disc q (⊤ : WithTop ℝ≥0)=0
        rw [disc,if_pos rfl]
      rw [ht,htop] at H
      exact H
    exact squeeze_zero_norm' (Eventually.of_forall (fun y => hg y ω)) hH
  · have K : ∀ᶠ y in 𝓝 x,D y ω < U y ω := ho.2.1.tendsto.eventually_lt ho.1.tendsto hr
    have hG : G x ω=0 := if_neg hr.not_gt
    rw [hG]
    exact tendsto_const_nhds.congr' (K.mono (fun _ h => (if_neg h.not_gt).symm))
