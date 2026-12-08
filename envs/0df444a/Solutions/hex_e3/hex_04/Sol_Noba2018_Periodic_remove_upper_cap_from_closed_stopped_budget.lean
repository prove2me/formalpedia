-- Prove2me | solution 1 for Noba2018.Periodic.remove_upper_cap_from_closed_stopped_budget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:51.43974+00:00
-- url     : https://prove2.me/submissions/01daa934-453c-4792-9fae-6e4c7639dc99

import Mathlib
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model


open MeasureTheory ProbabilityTheory Filter Set Metric ContinuousLinearMap AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

private theorem right_continuous_left_limits_bounded_on_window (U : ℝ≥0 → ℝ)
    (hR : ∀ t, ContinuousWithinAt U (Ici t) t)
    (hL : ∀ t > 0, ∃ l, Tendsto U (𝓝[<] t) (𝓝 l)) (H : ℝ≥0) :
    ∃ B, 0 ≤ B ∧ ∀ t ≤ H, ‖U t‖ ≤ B := by
  have hLoc (t : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∃ e > 0, ∀ s ∈ ball t e, ‖U s‖ ≤ B := by
    obtain ⟨l,hl⟩ : ∃ l : ℝ, Tendsto U (𝓝[<] t) (𝓝 l) := by
      by_cases ht : 0 < t
      · exact hL t ht
      · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        subst t
        have hI : Iio (0 : ℝ≥0) = ∅ := by ext s; simp
        exact ⟨0, by simp⟩
    let B := max ‖U t‖ ‖l‖ + 1
    have hbound (y : ℝ) (hy : ‖y‖ ≤ max ‖U t‖ ‖l‖) : {x : ℝ | ‖x‖ ≤ B} ∈ 𝓝 y := by
      have hY : ‖y‖ < B := hy.trans_lt (lt_add_one _)
      have hopen : IsOpen {x : ℝ | ‖x‖ < B} := isOpen_lt continuous_norm continuous_const
      exact mem_of_superset (hopen.mem_nhds hY) (fun x hx => (show ‖x‖ < B from hx).le)
    have Hr : ∀ᶠ s in 𝓝[Ici t] t, ‖U s‖ ≤ B := (hR t).tendsto (hbound _ (le_max_left _ _))
    have Hl : ∀ᶠ s in 𝓝[<] t, ‖U s‖ ≤ B := hl (hbound _ (le_max_right _ _))
    have he : ∀ᶠ s in 𝓝 t, ‖U s‖ ≤ B := by
      rw [← nhdsWithin_univ t, ← Iio_union_Ici (a := t), nhdsWithin_union, eventually_sup]
      exact ⟨Hl,Hr⟩
    obtain ⟨e,he0,he⟩ := Metric.eventually_nhds_iff.1 he
    exact ⟨B,by dsimp [B]; positivity,e,he0,he⟩
  choose B hB e he0 he using hLoc
  obtain ⟨W,hW⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) H)).elim_finite_subcover
    (fun t => ball t (e t)) (fun _ => isOpen_ball)
    (fun t _ => mem_iUnion.2 ⟨t,mem_ball_self (he0 t)⟩)
  refine ⟨∑ t ∈ W, B t,Finset.sum_nonneg fun t _ => hB t,fun t ht => ?_⟩
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.1 (hW (show t ∈ Icc 0 H from ⟨zero_le,ht⟩))
  exact (he i t hit).trans (Finset.single_le_sum (fun j _ => hB j) hi)

theorem finite_min_stop_clock_data {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (τ σ : Ω → ℝ≥0∞)
    (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) (H : ℝ≥0) :
    let τR := fun ω => min (τ ω) (σ ω)
    let θ := fun ω => (min (H : ℝ≥0∞) (τR ω)).toNNReal
    IsStoppingTime F τR ∧ Measurable θ ∧ (∀ ω, θ ω ≤ H) ∧
      (∀ s : ℝ≥0, MeasurableSet[F s] {ω | s < θ ω}) ∧
      (∀ ω, (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (τR ω)) := by
  dsimp only
  let τR := fun ω => min (τ ω) (σ ω)
  let θ := fun ω => (min (H : ℝ≥0∞) (τR ω)).toNNReal
  have he (ω : Ω) : (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (τR ω) :=
    ENNReal.coe_toNNReal (ne_of_lt ((min_le_left _ _).trans_lt ENNReal.coe_lt_top))
  have hs : IsStoppingTime F τR := by
    intro t
    have H' : {ω | τR ω ≤ (t : ℝ≥0∞)} = {ω | τ ω ≤ (t : ℝ≥0∞)} ∪ {ω | σ ω ≤ (t : ℝ≥0∞)} := by
      ext ω
      change min (τ ω) (σ ω) ≤ (t : ℝ≥0∞) ↔ _
      exact min_le_iff
    exact H' ▸ (hτ t).union (hσ t)
  have hθF (s : ℝ≥0) : MeasurableSet[F s] {ω | θ ω ≤ s} := by
    have H' : {ω | θ ω ≤ s} = {ω | (H : ℝ≥0∞) ≤ (s : ℝ≥0∞)} ∪ {ω | τR ω ≤ (s : ℝ≥0∞)} := by
      ext ω
      simp only [mem_ofPred_eq,mem_union,← ENNReal.coe_le_coe,he,min_le_iff]
    exact H' ▸ (MeasurableSet.const _).union (hs s)
  refine ⟨hs, ?_,fun ω => ENNReal.coe_le_coe.1 ((he ω).trans_le (min_le_left _ _)),?_,he⟩
  · apply measurable_of_Iic
    intro s
    exact F.le s _ (hθF s)
  · intro s
    have H' : {ω | s < θ ω} = {ω | θ ω ≤ s}ᶜ := by ext ω; simp [not_le]
    exact H' ▸ MeasurableSet.compl (hθF s)

private theorem finite_budget_of_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (W : ℕ → Ω → ℝ≥0∞) (V : Ω → ℝ≥0∞) (B : ℕ → ℝ≥0∞) (b : ℝ≥0∞)
    (hW : ∀ n, AEMeasurable (W n) P)
    (hV : ∀ᵐ ω ∂P, Tendsto (fun n => W n ω) atTop (𝓝 (V ω)))
    (hB : Tendsto B atTop (𝓝 b))
    (h : ∀ n, (∫⁻ ω, W n ω ∂P) ≤ B n) :
    (∫⁻ ω, V ω ∂P) ≤ b := by
  calc
    _ = ∫⁻ ω, liminf (fun n => W n ω) atTop ∂P :=
      lintegral_congr_ae (hV.mono fun ω hω => hω.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, W n ω ∂P) atTop := lintegral_liminf_le' hW
    _ ≤ liminf B atTop := liminf_le_liminf (Eventually.of_forall h)
    _ = b := hB.liminf_eq

end Noba2018.Periodic

open Noba2018.Periodic

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (U : ℝ≥0 → Ω → ℝ)
    (hU : ∀ t, Measurable (U t))
    (hRight : ∀ ω t, ContinuousWithinAt (U · ω) (Ici t) t)
    (hLeft : ∀ ω t, 0 < t → ∃ l, Tendsto (U · ω) (𝓝[<] t) (𝓝 l))
    (T : ℕ → Ω → ℝ≥0) (hT : ∀ i, Measurable (T i))
    (a : ℕ → Ω → ℝ) (ha : ∀ i, Measurable (a i))
    (τ : Ω → ℝ≥0∞) (hτ : IsStoppingTime 𝓕 τ)
    (H : ℝ≥0) (x q : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    let σ := fun R ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
    (∀ R, IsStoppingTime 𝓕 (σ R)) →
    (∀ R > x, (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ min (τ ω) (σ R ω) then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ R ω then
        ENNReal.ofReal (Real.exp (-q*(H : ℝ))*f (U H ω)) else 0) ∂P) ≤ ENNReal.ofReal (f x)) →
    (∫⁻ ω,
      (∑' n, if T n ω ≤ H ∧ (T n ω : ℝ≥0∞) ≤ τ ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) +
      (if (H : ℝ≥0∞) < τ ω then ENNReal.ofReal (Real.exp (-q*(H : ℝ))*f (U H ω)) else 0) ∂P) ≤
      ENNReal.ofReal (f x) := by
  dsimp only
  intro hσ hLimited
  let σ := fun R ω => ⨅ (t : ℝ≥0) (_ : R < U t ω), (t : ℝ≥0∞)
  let R (n : ℕ) := x+(n : ℝ)+1
  let Q : ℕ → Ω → ℝ≥0∞ := fun i ω => ENNReal.ofReal (Real.exp (-q*(T i ω : ℝ))*a i ω)
  let payTerminal : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-q*(H : ℝ))*f (U H ω))
  let W := fun n ω =>
    (∑' i, if T i ω ≤ H ∧ (T i ω : ℝ≥0∞) ≤ min (τ ω) (σ (R n) ω) then Q i ω else 0) +
    (if (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ (R n) ω then payTerminal ω else 0)
  let Λ := fun ω => (∑' i, if T i ω ≤ H ∧ (T i ω : ℝ≥0∞) ≤ τ ω then Q i ω else 0) +
    (if (H : ℝ≥0∞) < τ ω then payTerminal ω else 0)
  change (∫⁻ ω, Λ ω ∂P) ≤ ENNReal.ofReal (f x)
  refine finite_budget_of_limit W Λ (fun _ => ENNReal.ofReal (f x)) _ ?_ ?_ tendsto_const_nhds ?_
  · intro n
    apply Measurable.aemeasurable
    have H' := finite_min_stop_clock_data 𝓕 τ (σ (R n)) hτ (hσ (R n)) H
    let θ := fun ω => (min (H : ℝ≥0∞) (min (τ ω) (σ (R n) ω))).toNNReal
    have he (ω : Ω) (i : ℕ) :
        (T i ω ≤ H ∧ (T i ω : ℝ≥0∞) ≤ min (τ ω) (σ (R n) ω)) ↔ T i ω ≤ θ ω := by
      have heθ : (θ ω : ℝ≥0∞) = min (H : ℝ≥0∞) (min (τ ω) (σ (R n) ω)) := H'.2.2.2.2 ω
      constructor
      · intro h
        apply ENNReal.coe_le_coe.1
        rw [heθ]
        exact le_min (ENNReal.coe_le_coe.2 h.1) h.2
      · intro h
        have h' := (ENNReal.coe_le_coe.2 h).trans_eq heθ
        exact ⟨ENNReal.coe_le_coe.1 (h'.trans (min_le_left _ _)),h'.trans (min_le_right _ _)⟩
    have hQ (i : ℕ) : Measurable (Q i) :=
      ENNReal.measurable_ofReal.comp
        ((measurable_const.mul (measurable_coe_nnreal_real.comp (hT i))).exp.mul (ha i))
    have hpayTerminal : Measurable payTerminal := ENNReal.measurable_ofReal.comp (measurable_const.mul (hf.comp (hU H)))
    have hgate : MeasurableSet {ω | (H : ℝ≥0∞) < τ ω ∧ (H : ℝ≥0∞) < σ (R n) ω} :=
      (𝓕.le H _ (hτ.measurableSet_gt H)).inter
        (𝓕.le H _ ((hσ (R n)).measurableSet_gt H))
    apply Measurable.add _ (hpayTerminal.ite hgate measurable_const)
    apply Measurable.ennreal_tsum
    intro i
    simpa only [he] using (hQ i).ite (measurableSet_le (hT i) H'.2.1) measurable_const
  · filter_upwards with ω
    obtain ⟨B,hB,hWindow⟩ := right_continuous_left_limits_bounded_on_window (U · ω)
      (hRight ω) (hLeft ω) (H+1)
    obtain ⟨N,hN⟩ := exists_nat_gt (B-x)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hr : B < R n := by
      have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
      dsimp [R]
      linarith
    have hσH : (H : ℝ≥0∞) < σ (R n) ω := by
      have hStrict : (H : ℝ≥0∞) < ((H+1 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_lt_coe.2 (lt_add_one _)
      refine hStrict.trans_le (le_iInf fun t => le_iInf fun ht => ?_)
      apply ENNReal.coe_le_coe.2
      by_contra! h
      exact ht.not_ge ((le_abs_self (U t ω)).trans ((hWindow t h.le).trans hr.le))
    have hc (i : ℕ) :
        (T i ω ≤ H ∧ (T i ω : ℝ≥0∞) ≤ min (τ ω) (σ (R n) ω)) ↔
          (T i ω ≤ H ∧ (T i ω : ℝ≥0∞) ≤ τ ω) := by
      rw [le_min_iff]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
        (ENNReal.coe_le_coe.2 h.1).trans hσH.le⟩⟩
    simp only [Λ,W,hc,hσH,and_true]
  · intro n
    have hr : x < R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hLimited (R n) hr
