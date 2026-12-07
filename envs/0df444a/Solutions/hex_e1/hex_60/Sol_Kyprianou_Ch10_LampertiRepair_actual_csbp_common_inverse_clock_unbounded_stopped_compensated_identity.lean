-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_csbp_common_inverse_clock_unbounded_stopped_compensated_identity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:42:25.444496+00:00
-- url     : https://prove2.me/submissions/3525024a-2e42-4186-b716-2a4b61188efb

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch10_Bridges_occupation_inverse_below_total_progeny
import Theorems.hex_b6.hex_87.Thm_Kyprianou_Ch10_LampertiRepair_locally_bounded_right_continuous_martingale_in_right_filtration
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_5b.hex_e3.Thm_Kyprianou_Ch10_LampertiRepair_actual_csbp_exponential_martingale_in_original_history
import Theorems.hex_a8.hex_1e.Thm_Kyprianou_Ch10_LampertiRepair_original_population_occupation_inverse_is_a_common_stopping_family
import Theorems.hex_a5.hex_12.Thm_Kyprianou_Ch10_LampertiRepair_actual_population_tends_to_zero_on_finite_occupation
import Theorems.hex_bf.hex_0f.Thm_Kyprianou_Ch10_LampertiRepair_physical_compensator_converges_on_finite_occupation
import Theorems.hex_0d.hex_e6.Thm_Kyprianou_Ch10_LampertiRepair_occupation_clock_remains_in_budget_at_or_before_inverse
import Theorems.hex_cf.hex_ce.Thm_Kyprianou_Ch10_LampertiRepair_physical_exponential_compensator_bounded_by_occupation
import Theorems.hex_23.hex_63.Thm_Kyprianou_Ch10_LampertiRepair_actual_unbounded_stopped_history_optional_sampling_from_limits

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 650000

theorem solution
    {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (x : Time) :
    ∃ (F : Filtration Time m) (θ : Mass → Ω → Mass)
      (hθ : ∀ a, IsStoppingTime F.rightCont (θ a)),
      (∀ a, F a = naturalPast Y a) ∧
      (∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a) ∧
      (∀ w, Monotone (fun a => θ a w)) ∧
      ∀ q : Time, 0 < q → ∃ R : Time → Ω → ℝ,
      (∀ᵐ w ∂Y.law x, ∀ a : Time,
        let K (r : ℝ) := (Y.process r.toNNReal w).toReal *
          (Mechanism.psi T q * Real.exp (-((q : ℝ) * (Y.process r.toNNReal w).toReal)))
        R a w = if θ a w = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K r else
          (expNegMass q (Y.process (θ a w).toNNReal w)).toReal -
            ∫ r in Ioc (0 : ℝ) (θ a w).toReal, K r) ∧
      ∀ a b : Time, a ≤ b → ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
        (∫ w in A, R a w ∂Y.law x) = ∫ w in A, R b w ∂Y.law x := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  obtain ⟨F,θ,hF,hθ,hθm,hθEq⟩ :=
    Kyprianou.Ch10.LampertiRepair.original_population_occupation_inverse_is_a_common_stopping_family Y hY x
  refine ⟨F,θ,hθ,hF,hθEq,hθm,?_⟩
  intro q hq
  obtain ⟨p,hp,hLap⟩ := hID
  obtain ⟨F',M,C,hF',hm,hRep,hr,hBnd⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_csbp_exponential_martingale_in_original_history Y hB hM hY T p hp hLap x q hq
  have heF : F' = F := Filtration.ext (funext fun a => (hF' a).trans (hF a).symm)
  subst F'
  have hEnv (a : Time) : ∀ᵐ w ∂P, ∀ t ≤ a, ‖M t w‖ ≤ 1+C*a :=
    Eventually.of_forall fun w t ht => hBnd t a ht w
  have hFrc : Martingale M F.rightCont P :=
    Kyprianou.Ch10.LampertiRepair.locally_bounded_right_continuous_martingale_in_right_filtration
      P F M hm hr (fun a =>
        ⟨fun _ => 1 + C*a,integrable_const _,hEnv a⟩)
  obtain ⟨H,hH,hHExact⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hFinZero := Kyprianou.Ch10.LampertiRepair.actual_population_tends_to_zero_on_finite_occupation Y hB hM hY T ⟨p,hp,hLap⟩ x
  let K (w : Ω) (r : ℝ) := (Y.process r.toNNReal w).toReal *
    (Mechanism.psi T q * Real.exp (-((q : ℝ)*(Y.process r.toNNReal w).toReal)))
  let R (a : Time) (w : Ω) := if θ (a : Mass) w = ⊤ then 1 - ∫ r in Ioi (0 : ℝ), K w r else
    M (θ (a : Mass) w).toNNReal w
  have hLim (a : Time) : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => M (min (n : Mass) (θ a w)).toNNReal w)
      atTop (𝓝 (R a w)) := by
    filter_upwards [hθEq,hFinZero,hRep,hHExact x] with w hw hz hmR hVer
    by_cases h : θ a w = ⊤
    · have hMeas : Measurable (fun t : Time => Y.process t w) := by
        have HH := hH.comp (measurable_id.prodMk (measurable_const (a := w)))
        convert HH using 1
        funext t
        exact (hVer t).symm
      have hMeas' : Measurable (fun s : ℝ => Y.process s.toNNReal w) := hMeas.comp measurable_real_toNNReal
      have hTf : Progeny.total Y.process w ≤ (a : Mass) := by
        have H' := Kyprianou.Ch10.Bridges.occupation_inverse_below_total_progeny Y.process w hMeas' a
        exact le_of_not_gt (fun hn => (H'.mpr hn).ne ((hw (a : Mass)).symm.trans h))
      have ht : (∫⁻ s in Ici (0 : ℝ), Y.process s.toNNReal w ∂volume) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.coe_ne_top hTf
      have hz0 := hz ht
      have hE := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous q hq).2.continuousAt.tendsto.comp hz0
      have hI := Kyprianou.Ch10.LampertiRepair.physical_compensator_converges_on_finite_occupation (fun t => Y.process t w) hMeas q (Mechanism.psi T q) ht
      have hSucc : Tendsto (fun t : Time => M t w) atTop (𝓝 (1 - ∫ r in Ioi (0 : ℝ), K w r)) := by
        have hE' : Tendsto (fun t : Time => (expNegMass q (Y.process t w)).toReal) atTop (𝓝 1) := by
          simpa [expNegMass,Function.comp_def] using hE
        exact (hE'.sub hI).congr (fun t => (hmR t).symm)
      have hN : Tendsto (fun n : ℕ => (n : Time)) atTop atTop := tendsto_natCast_atTop_atTop
      have hSeq := hSucc.comp hN
      simpa only [R,h,if_pos,min_eq_left le_top,ENNReal.toNNReal_natCast,Function.comp_def] using hSeq
    · have hc : ((θ a w).toNNReal : Mass) = θ a w := ENNReal.coe_toNNReal h
      obtain ⟨n,hn⟩ := exists_nat_ge (θ a w).toNNReal
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with k hk
      have hh : θ a w ≤ (k : Mass) := by
        rw [← hc]
        exact ENNReal.coe_le_coe.mpr (hn.trans (Nat.cast_le.mpr hk))
      simp only [R,h,if_false,min_eq_right hh]
  have hBndActual (a : Time) : ∀ᵐ w ∂P, ∀ n : ℕ,
      ‖M (min (n : Mass) (θ a w)).toNNReal w‖ ≤ 1 + |Mechanism.psi T q| * (a : ℝ) := by
    filter_upwards [hRep,hθEq] with w hMw hθw
    intro n
    let t := (min (n : Mass) (θ a w)).toNNReal
    have ht : (t : Mass) ≤ Clock.inverse (Clock.occupation Y.process w) a := by
      change ((min (n : Mass) (θ a w)).toNNReal : Mass) ≤ _
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _)),hθw]
      exact min_le_right _ _
    have hOcc := Kyprianou.Ch10.LampertiRepair.occupation_clock_remains_in_budget_at_or_before_inverse Y.process w (a : Mass) t ht
    have hComp := Kyprianou.Ch10.LampertiRepair.physical_exponential_compensator_bounded_by_occupation Y.process w q t a (Mechanism.psi T q) hOcc
    have hExp : ‖(expNegMass q (Y.process t w)).toReal‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hy : Y.process t w = ⊤
      · simp [expNegMass,hy]
      simp only [expNegMass,hy,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
    rw [hMw t]
    exact (norm_sub_le _ _).trans (add_le_add hExp hComp)
  refine ⟨R,?_,?_⟩
  · filter_upwards [hRep] with w hw
    intro a
    by_cases h : θ a w = ⊤
    · simp [R,K,h]
    · simpa only [R,K,h,if_false,ENNReal.toReal] using hw (θ a w).toNNReal
  intro a b hab A hA
  have hOrd (w : Ω) : θ (a : Mass) w ≤ θ (b : Mass) w :=
    hθm w (ENNReal.coe_le_coe.mpr hab)
  have hc : 0 ≤ 1 + |Mechanism.psi T q| * (b : ℝ) := by positivity
  apply Kyprianou.Ch10.LampertiRepair.actual_unbounded_stopped_history_optional_sampling_from_limits P F.rightCont M hFrc hr
    (fun s => 1+C*s) hEnv (θ a) (θ b) (hθ a) (hθ b) hOrd (R a) (R b)
      (1 + |Mechanism.psi T q| * (b : ℝ)) hc _ (hLim a) (hLim b) _ A hA
  · filter_upwards [hBndActual a,hBndActual b] with w ha hb
    intro n
    exact ⟨(ha n).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hab) (abs_nonneg _))),hb n⟩
  · exact Eventually.of_forall fun w hw => by simp [R,hw,top_unique (hw ▸ hOrd w)]
