-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4DelayedPolicyValueFatou
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:54:57.463969+00:00
-- url     : https://prove2.me/submissions/090bb009-24c8-43e6-b978-4938aa6b6f5b

import Theorems.hex_e7.hex_4d.Thm_Renaud2019_Parisian_Bridges_m4JointLevelClock
import Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
import Theorems.hex_58.hex_94.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyCashByInverse
import Theorems.hex_b2.hex_d1.Thm_Renaud2019_Parisian_Bridges_m4DelayedCashFatou
import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_18.hex_94.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_adapted_rightCont
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Policy-level liminf domination from convergence of funded payment
clocks and delaying every cumulative payment. This works for the true
possibly infinite Parisian cash value. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x p q : ℝ) (hp : 0 ≤ p) (D : ℝ≥0 → Ω → ℝ) (Dg : ℕ → ℝ≥0 → Ω → ℝ)
    (hD : IsParisianPolicy L x D) (hDg : ∀ n, IsParisianPolicy L x (Dg n))
    (hDom : ∀ n t ω, Dg n t ω ≤ D t ω)
    (hT : ∀ ω y, 0 < y →
      Tendsto (fun n => ⨅ (t : ℝ≥0) (_ : y < rightLimit (Dg n) t ω), (t:ℝ≥0∞)) atTop
        (𝓝 (⨅ (t : ℝ≥0) (_ : y < rightLimit D t ω), (t:ℝ≥0∞)))) :
    occupationPolicyValue L p q x D ≤
      liminf (fun n => occupationPolicyValue L p q x (Dg n)) atTop := by
  letI : IsProbabilityMeasure P := L.isProbability
  let Z := Ω × ℝ
  let μ : Measure Z := P.prod (volume.restrict (Ioi (0:ℝ)))
  let C (E : ℝ≥0 → Ω → ℝ) (z : Z) := if 0 < z.2 then
    (⨅ (t : ℝ≥0) (_ : z.2 < rightLimit E t z.1), (t:ℝ≥0∞)) else ⊤
  let W (E : ℝ≥0 → Ω → ℝ) (z : Z) (t : ℝ≥0) := ENNReal.ofReal
    (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (riskProcess L x E) t z.1).toReal))
  let F (E : ℝ≥0 → Ω → ℝ) (z : Z) := if C E z < ⊤ then W E z (C E z).toNNReal else 0
  have hU (E : ℝ≥0 → Ω → ℝ) (hE : IsParisianPolicy L x E) :
      Measurable (Function.uncurry (riskProcess L x E)) :=
    (measurable_const.add (chat04_levy_joint_time_state_measurable L)).sub hE.2.1
  have hCM (E : ℝ≥0 → Ω → ℝ) (hE : IsParisianPolicy L x E) : Measurable (C E) := by
    have hR : ∀ t, Measurable (fun ω => rightLimit E t ω) := fun t =>
      (dividendStrategy_rightLimit_adapted_rightCont E hE.1 t).mono (𝓕.rightCont.le _) le_rfl
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (Bridges.m4JointLevelClock (rightLimit E) hR
        (dividendStrategy_rightLimit_rightContinuous E hE.1)) measurable_const
  have hFM (E : ℝ≥0 → Ω → ℝ) (hE : IsParisianPolicy L x E) : Measurable (F E) :=
    Measurable.ite (measurableSet_lt (hCM E hE) measurable_const)
      ((Bridges.m4JointPolicyOccupationWeight (riskProcess L x E) (hU E hE) p q).comp
        ((hCM E hE).ennreal_toNNReal.prodMk measurable_fst)) measurable_const
  have hEq (E : ℝ≥0 → Ω → ℝ) (hE : IsParisianPolicy L x E) :
      occupationPolicyValue L p q x E = ∫⁻ z, F E z ∂μ := by
    rw [Bridges.m4ActualPolicyCashByInverse L p q x E hE,
      show μ = P.prod (volume.restrict (Ioi (0:ℝ))) from rfl,lintegral_prod _ (hFM E hE).aemeasurable]
    apply lintegral_congr
    intro ω
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    change 0 < y at hy
    have hCpos : C E (ω,y) = ⨅ (t : ℝ≥0) (_ : y < rightLimit E t ω), (t : ℝ≥0∞) := by
      change (if 0 < y then _ else ⊤) = _
      rw [if_pos hy]
    change _ = F E (ω,y)
    simp only [F,hCpos,W]
  have hWC (z : Z) : Continuous (W D z) := by
    exact Bridges.m4ContinuousOccupationDiscount (riskProcess L x D)
      (fun ξ => (hU D hD).comp (measurable_id.prodMk measurable_const)) p q z.1
  have hWD (n : ℕ) (z : Z) (t : ℝ≥0) : W D z t ≤ W (Dg n) z t := by
    let B (E : ℝ≥0 → Ω → ℝ) : Set ℝ := {s | 0 < s ∧ s ≤ (t:ℝ) ∧ riskProcess L x E s.toNNReal z.1 < 0}
    have hB : B (Dg n) ⊆ B D := by
      intro s hs
      exact ⟨hs.1,hs.2.1,(sub_le_sub_left (hDom n s.toNNReal z.1) _).trans_lt hs.2.2⟩
    have hFin : volume (B D) ≠ ⊤ := ne_of_lt
      ((measure_mono (μ := volume) (show B D ⊆ Icc (0:ℝ) (t:ℝ) from fun s hs => ⟨hs.1.le,hs.2.1⟩)).trans_lt
        isCompact_Icc.measure_lt_top)
    have hO := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hFin (measure_mono hB)) hp
    change ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(volume (B D)).toReal)) ≤
      ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(volume (B (Dg n))).toReal))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (sub_le_sub_left hO _))
  have hCT (z : Z) : Tendsto (fun n => C (Dg n) z) atTop (𝓝 (C D z)) := by
    by_cases hz : 0 < z.2
    · simpa only [C,if_pos hz] using hT z.1 z.2 hz
    · simp [C,hz,tendsto_const_nhds]
  simpa only [hEq D hD,show (fun n => occupationPolicyValue L p q x (Dg n)) =
      (fun n => ∫⁻ z, F (Dg n) z ∂μ) from funext (fun n => hEq (Dg n) (hDg n))] using
    Bridges.m4DelayedCashFatou μ (C D) (fun n => C (Dg n)) (W D)
      (fun n => W (Dg n)) hCT hWC hWD (fun n => hFM (Dg n) (hDg n))
