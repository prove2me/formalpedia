-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_population_exponential_martingale_converges_on_finite_occupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:24:16.62474+00:00
-- url     : https://prove2.me/submissions/1666ac0b-2b23-4f19-9704-b14f7e1f694e

import Theorems.hex_b6.hex_87.Thm_Kyprianou_Ch10_LampertiRepair_locally_bounded_right_continuous_martingale_in_right_filtration
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_5b.hex_e3.Thm_Kyprianou_Ch10_LampertiRepair_actual_csbp_exponential_martingale_in_original_history
import Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch10_LampertiRepair_original_population_occupation_inverse_is_a_common_stopping_family
import Theorems.hex_ef.hex_26.Thm_Kyprianou_Ch10_LampertiRepair_true_clamped_original_martingale_keeps_history_integral
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_cf.hex_ce.Thm_Kyprianou_Ch10_LampertiRepair_physical_exponential_compensator_bounded_by_occupation
import Theorems.hex_c6.hex_b4.Thm_Kyprianou_Ch10_LampertiRepair_uniformly_bounded_right_history_martingale_converges

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x q : Time) (hq : 0 < q) :
    ∃ M : Time → Ω → ℝ,
      (∀ᵐ w ∂Y.law x, ∀ t : Time,
        M t w = (expNegMass q (Y.process t w)).toReal -
          ∫ r in Ioc (0 : ℝ) (t : ℝ), (Y.process r.toNNReal w).toReal *
            (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))) ∧
      ∀ᵐ w ∂Y.law x,
        (∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume) ≠ ⊤ →
        ∃ l : ℝ, Tendsto (fun t : Time => M t w) atTop (𝓝 l) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  obtain ⟨p,hp,hLap⟩ := hID
  obtain ⟨F,M,C,hF,hm,hRep,hr,hBnd⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_csbp_exponential_martingale_in_original_history Y hB hM hY T p hp hLap x q hq
  obtain ⟨F',θ,hF',hθ,hθm,hθEq⟩ := Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family Y hY x
  have heF : F' = F := Filtration.ext (funext fun a => (hF' a).trans (hF a).symm)
  subst F'
  have hEnv (a : Time) : ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ 1+C*a :=
    Eventually.of_forall fun w t ht => hBnd t a ht w
  have hFrc : Martingale M F.rightCont P :=
    Kyprianou.Ch10.LampertiRepair.locally_bounded_right_continuous_martingale_in_right_filtration
      P F M hm hr (fun a =>
        ⟨fun _ => 1 + C * a, integrable_const _, hEnv a⟩)
  have hcapped (n : ℕ) : ∀ᵐ w ∂P,
      ∃ l : ℝ, Tendsto (fun t : Time => M (min (t : Mass) (θ n w)).toNNReal w) atTop (𝓝 l) := by
    obtain ⟨W,hW,hWI,hWExact,hPast⟩ := Kyprianou.Ch10.LampertiRepair.true_clamped_original_martingale_keeps_history_integral P F.rightCont M hFrc hr
      (fun a => 1+C*a) hEnv (θ n) (hθ n)
    let K : Time := n
    let B : ℝ := 1+|Mechanism.psi T q| *(K : ℝ)
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    have hRight : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => W s w) (Ici t) t := by
      filter_upwards [hWExact,hr] with w hw hRc
      have hWfun : (fun s : Time => W s w) =
          (fun s : Time => M (min (s : Mass) (θ n w)).toNNReal w) := funext hw
      rw [hWfun]
      by_cases h : θ n w = ⊤
      · simpa only [h,min_eq_left le_top,ENNReal.toNNReal_coe] using hRc
      ·
        have hMin (s : Time) : (min (s : Mass) (θ n w)).toNNReal = min s (θ n w).toNNReal := by
          conv_lhs => rw [← ENNReal.coe_toNNReal h]
          rw [← ENNReal.coe_min,ENNReal.toNNReal_coe]
        simp only [hMin]
        intro t
        have Hc : ContinuousWithinAt (fun s : Time => min s (θ n w).toNNReal) (Ici t) t :=
          (continuous_id.min continuous_const).continuousAt.continuousWithinAt
        have Hm : MapsTo (fun s : Time => min s (θ n w).toNNReal) (Ici t) (Ici (min t (θ n w).toNNReal)) :=
          fun a ha => (show min t (θ n w).toNNReal ≤ min a (θ n w).toNNReal from
            min_le_min_right _ (show t ≤ a from ha))
        have Ht : Tendsto (fun s : Time => min s (θ n w).toNNReal) (𝓝[≥] t)
            (𝓝[≥] (min t (θ n w).toNNReal)) := Hc.tendsto_nhdsWithin Hm
        exact (hRc (min t (θ n w).toNNReal)).tendsto.comp Ht
    have hBound : ∀ᵐ w ∂P, ∀ a : Time, ‖W a w‖ ≤ B := by
      filter_upwards [hWExact,hRep,hθEq] with w hw hMw hθw
      intro a
      let t := (min (a : Mass) (θ n w)).toNNReal
      have ht : (t : Mass) ≤ Clock.inverse (Clock.occupation Y.process w) n := by
        change ((min (a : Mass) (θ n w)).toNNReal : Mass) ≤ _
        rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)),hθw]
        exact min_le_right _ _
      have hOcc := Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse Y.process w (n : Mass) t ht
      have hComp := Kyprianou.Ch10.LampertiRepair.physical_exponential_compensator_bounded_by_occupation Y.process w q t K (Mechanism.psi T q) hOcc
      have hExp : ‖(expNegMass q (Y.process t w)).toReal‖ ≤ 1 := by
        rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
        by_cases hy : Y.process t w = ⊤
        · simp [expNegMass,hy]
        simp only [expNegMass,hy,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
      rw [hw a,hMw t]
      exact (norm_sub_le _ _).trans (add_le_add hExp hComp)
    have He := Kyprianou.Ch10.LampertiRepair.uniformly_bounded_right_history_martingale_converges P F.rightCont W hW hWI hPast hRight B hB0 hBound
    filter_upwards [He,hWExact] with w hw hEq
    exact hw.imp (fun _ hl => hl.congr hEq)
  refine ⟨M,hRep,?_⟩
  filter_upwards [ae_all_iff.mpr hcapped,hθEq] with w hw he
  intro hFin
  obtain ⟨n,hn⟩ := exists_nat_ge ((∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume).toNNReal)
  have hLe : ∀ t : Time, Clock.occupation Y.process w t ≤ (n : Mass) := by
    intro t
    change (∫⁻ s in Icc (0:ℝ) (t:ℝ), Y.process s.toNNReal w ∂volume) ≤ _
    have hIncl : Icc (0:ℝ) (t:ℝ) ⊆ Ici 0 := fun _ hz => hz.1
    refine (lintegral_mono_set hIncl).trans ?_
    have H := ENNReal.coe_le_coe.mpr hn
    rw [ENNReal.coe_toNNReal hFin] at H
    exact H
  have hSup : θ n w = ⊤ := by
    rw [he,Clock.inverse]
    have H : {v : Mass | v ≠ ⊤ ∧ (n : Mass) < Clock.occupation Y.process w v.toNNReal} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun v hv => hv.2.not_ge (hLe v.toNNReal)
    rw [H,sInf_empty]
  simpa only [hSup,min_eq_left le_top,ENNReal.toNNReal_coe] using hw n
