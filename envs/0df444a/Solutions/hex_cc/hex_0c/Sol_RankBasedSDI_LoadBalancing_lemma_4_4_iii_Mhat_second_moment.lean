-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_iii_Mhat_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:53:12.922846+00:00
-- url     : https://prove2.me/submissions/11f748d8-a467-4de7-96ac-ade7b5b0a440

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths
import Definitions.hex_00.hex_66.Def_RankBasedSDI_LoadBalancing_Rank
import Definitions.hex_3e.hex_bc.Def_RankBasedSDI_LoadBalancing_PoissonProcess
import Definitions.hex_81.hex_d4.Def_RankBasedSDI_LoadBalancing_StochasticBasis
import Definitions.hex_c5.hex_dc.Def_RankBasedSDI_LoadBalancing_Reflection
import Definitions.hex_3d.hex_fe.Def_RankBasedSDI_LoadBalancing_CTight
import Definitions.hex_5f.hex_c4.Def_RankBasedSDI_LoadBalancing_RankBasedEquations
import Definitions.hex_47.hex_bd.Def_RankBasedSDI_LoadBalancing_Model
import Definitions.hex_4b.hex_aa.Def_RankBasedSDI_LoadBalancing_ScaledProcesses
import Theorems.hex_43.hex_f1.Thm_RankBasedSDI_LoadBalancing_lemma_4_3
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal Nat
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_m2
open RankBasedSDI.LoadBalancing
theorem cadlag_measurable_max (f : ℝ → ℝ) (hf : IsCadlag f) :
    Measurable (fun s => f (max s 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun s => f (g n s)) := by
    intro n
    have : (fun s => f (g n s)) =
        (fun k : ℕ => f (((k : ℝ) + 1) / ((n : ℝ) + 1))) ∘ (fun s : ℝ => ⌊((n : ℝ) + 1) * s⌋₊) :=
      rfl
    rw [this]
    exact measurable_from_nat.comp (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  intro s
  have hc := hf.1 (max s 0) (le_max_right _ _)
  refine hc.tendsto.comp ?_
  have hlow : ∀ n : ℕ, max s 0 < g n s := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp only [hg]
    rw [lt_div_iff₀ hn]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs]
      have := Nat.lt_floor_add_one (((n : ℝ) + 1) * s)
      linarith
    · rw [max_eq_right hs]
      have : (0 : ℝ) ≤ (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) := Nat.cast_nonneg _
      linarith
  have hup : ∀ n : ℕ, g n s ≤ max s 0 + 1 / ((n : ℝ) + 1) := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    show ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) ≤ max s 0 + 1 / ((n : ℝ) + 1)
    rw [div_le_iff₀ hn]
    have key : (max s 0 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) * max s 0 + 1 := by
      field_simp
    rw [key]
    have : (⌊((n : ℝ) + 1) * s⌋₊ : ℝ) ≤ ((n : ℝ) + 1) * max s 0 := by
      rcases le_total 0 s with hs | hs
      · rw [max_eq_left hs]; exact Nat.floor_le (by positivity)
      · rw [max_eq_right hs, Nat.floor_eq_zero.2 (by nlinarith)]; simp
    linarith
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Filter.Eventually.of_forall fun n => (hlow n).le⟩
  have h2 : Tendsto (fun n : ℕ => max s 0 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (max s 0)) := by
    have := (tendsto_const_nhds (x := max s 0)).add tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => (hlow n).le) hup

theorem meas_rankCount {N : ℕ} (i : Fin N) :
    Measurable (fun x : Fin N → ℝ => rankCount x i) := by
  classical
  unfold rankCount
  simp only [Finset.card_filter]
  refine (Finset.measurable_sum _ fun j _ => ?_).add (Finset.measurable_sum _ fun j _ => ?_)
  · exact Measurable.ite (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i))
      measurable_const measurable_const
  · refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hji : j ≤ i
    · simp only [hji, true_and]
      exact measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply i)
    · simp only [hji, false_and, Set.setOf_false, MeasurableSet.empty]

theorem meas_rank {N : ℕ} (i : Fin N) : Measurable (fun x : Fin N → ℝ => rank x i) := by
  refine measurable_to_countable' fun k => ?_
  have : (fun x : Fin N → ℝ => rank x i) ⁻¹' {k} =
      (fun x : Fin N → ℝ => rankCount x i - 1) ⁻¹' {k.val} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff]
    rfl
  rw [this]
  exact ((meas_rankCount i).sub_const 1) (measurableSet_singleton _)

theorem p_le_one {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (r : Fin N) : S.p r ≤ 1 := by
  rw [← S.p_sum]
  exact Finset.single_le_sum (f := S.p) (fun j _ => S.p_nonneg j) (Finset.mem_univ r)

variable {N : ℕ}
/-! ### Interval integrability of the rank-based integrand -/

theorem pint {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ) (ω : Ω)
    (i : Fin N) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun x => S.p (rank (fun j => S.X n j ω x) i)) volume a b := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
    Set.mem_Ici.2 (le_trans (le_min ha hb) hx.1)
  have h1 : IntegrableOn q' (Set.uIcc a b) := by
    refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      hq'm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
    exact p_le_one S _
  have h2 : IntegrableOn q (Set.uIcc a b) := by
    refine h1.congr_fun (fun x hx => ?_) measurableSet_uIcc
    simp only [hq, hq', max_eq_left (Set.mem_Ici.1 (hsub hx))]
  exact h2.intervalIntegrable

theorem pois_shift1 (r : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} = (r : ℝ) * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp

theorem pois_shift2 (r : ℝ≥0) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 2} =
    (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
  simp only [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have h3 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem pois_one (r : ℝ≥0) : HasSum (fun n ↦ (poissonMeasure r).real {n}) 1 := by
  simpa only [poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r

theorem pois_mean (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) * (poissonMeasure r).real {n}) (r : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have key : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * (poissonMeasure r).real {n + 1} =
      (r : ℝ) * (poissonMeasure r).real {n} := pois_shift1 r
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left (r : ℝ)

theorem pois_fact2 (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ ((n : ℝ) * ((n : ℝ) - 1)) * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2) := by
  apply (hasSum_nat_add_iff' 2).mp
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    zero_mul, zero_add, sub_self, mul_zero, sub_zero]
  have key : ∀ n : ℕ, (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * (poissonMeasure r).real {n + 2} =
      (r : ℝ) ^ 2 * (poissonMeasure r).real {n} := by
    intro n
    have : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
    exact pois_shift2 r n
  simp_rw [key]
  simpa [mul_one] using (pois_one r).mul_left ((r : ℝ) ^ 2)

theorem pois_sq_sum (r : ℝ≥0) :
    HasSum (fun (n : ℕ) ↦ (n : ℝ) ^ 2 * (poissonMeasure r).real {n}) ((r : ℝ) ^ 2 + r) := by
  convert (pois_fact2 r).add (pois_mean r) using 1
  ext n; ring

theorem poisson_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r : ℝ≥0}
    (hX : HasLaw X ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) P) :
    Integrable (fun ω => X ω ^ 2) P ∧ ∫ ω, X ω ^ 2 ∂P = (r : ℝ) ^ 2 + r := by
  have hs := pois_sq_sum r
  simp only [poissonMeasure_real_singleton] at hs
  have hint : Integrable (fun x : ℝ => x ^ 2) ((poissonMeasure r).map (fun k : ℕ => (k : ℝ))) := by
    rw [integrable_map_measure (by fun_prop)
      (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable, integrable_poissonMeasure_iff]
    refine hs.summable.congr fun n => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow, Nat.abs_cast]
    ring
  constructor
  · rw [← hX.map_eq] at hint
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).1 hint
  · have := hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, integral_map (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).aemeasurable
      (by fun_prop), integral_poissonMeasure]
    rw [← hs.tsum_eq]
    congr 1; ext n; simp [smul_eq_mul]; ring


/-! ### Increments of the routed arrivals and of the compensator -/

theorem sum_incr (c : ℕ → ℝ) (hc0 : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    0 ≤ (∑ k ∈ Finset.Icc 1 b, c k) - ∑ k ∈ Finset.Icc 1 a, c k ∧
      (∑ k ∈ Finset.Icc 1 b, c k) - ∑ k ∈ Finset.Icc 1 a, c k ≤ (b : ℝ) - a := by
  have e : ∀ m : ℕ, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => Finset.Icc_add_one_left_eq_Ioc 0 m
  rw [e, e, ← Finset.sum_Ioc_consecutive c (Nat.zero_le a) hab, add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun k _ => hc0 k, ?_⟩
  calc ∑ k ∈ Finset.Ioc a b, c k ≤ ∑ _k ∈ Finset.Ioc a b, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => hc1 k
    _ = (b : ℝ) - a := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hab]

theorem incr_A {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω)
    (hr : ∀ t : ℝ, 0 ≤ t → S.A n i ω t =
      routedCount (fun j => S.X n j ω) (S.A0 n ω) (fun k => S.θ n k ω) i t)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ S.A n i ω u - S.A n i ω s ∧ S.A n i ω u - S.A n i ω s ≤ S.A0 n ω u - S.A0 n ω s := by
  obtain ⟨-, hnat, hmono, -⟩ := S.A0_poisson n
  have hu : 0 ≤ u := hs.trans hsu
  obtain ⟨ks, hks⟩ := hnat ω s hs
  obtain ⟨ku, hku⟩ := hnat ω u hu
  have hle : ks ≤ ku := by
    have := hmono ω (Set.mem_Ici.2 hs) (Set.mem_Ici.2 hu) hsu
    rw [hks, hku] at this
    exact_mod_cast this
  rw [hr s hs, hr u hu]
  unfold routedCount
  rw [hks, hku, Nat.floor_natCast, Nat.floor_natCast]
  exact sum_incr _ (fun k => by split_ifs <;> norm_num) (fun k => by split_ifs <;> norm_num) hle

theorem incr_I {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) (n : ℕ)
    (i : Fin N) (ω : Ω) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    0 ≤ (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ∧
      (∫ x in (0 : ℝ)..u, S.p (rank (fun j => S.X n j ω x) i)) -
        ∫ x in (0 : ℝ)..s, S.p (rank (fun j => S.X n j ω x) i) ≤ u - s := by
  have hu : 0 ≤ u := hs.trans hsu
  rw [intervalIntegral.integral_interval_sub_left (pint S n ω i 0 u le_rfl hu)
    (pint S n ω i 0 s le_rfl hs)]
  constructor
  · exact intervalIntegral.integral_nonneg hsu (fun x _ => S.p_nonneg _)
  · have := intervalIntegral.integral_mono_on hsu (pint S n ω i s u hs hu)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => p_le_one S _)
    simpa using this

theorem mhat_incr_sq {Ω : Type*} [MeasurableSpace Ω] (S : LoadBalancingSequence Ω N) {n : ℕ}
    (hn : 0 < n) (i : Fin N) (ω : Ω)
    (hr : ∀ t : ℝ, 0 ≤ t → S.A n i ω t =
      routedCount (fun j => S.X n j ω) (S.A0 n ω) (fun k => S.θ n k ω) i t)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) :
    (Mhat S n ω u i - Mhat S n ω s i) ^ 2 ≤
      ((S.A0 n ω u - S.A0 n ω s) ^ 2 + ((S.lam0 n : ℝ) * (u - s)) ^ 2) / n := by
  obtain ⟨a1, a2⟩ := incr_A S n i ω hr hs hsu
  obtain ⟨b1, b2⟩ := incr_I S n i ω hs hsu
  set I : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, S.p (rank (fun j => S.X n j ω x) i) with hI
  have hsq : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e : Mhat S n ω u i - Mhat S n ω s i =
      ((S.A n i ω u - S.A n i ω s) - (S.lam0 n : ℝ) * (I u - I s)) / Real.sqrt n := by
    simp only [Mhat, Ahat, Phat, hI]
    field_simp
    ring
  rw [e, div_pow, Real.sq_sqrt (by positivity)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine div_le_div_of_nonneg_right ?_ hn'.le
  have hl : (0 : ℝ) ≤ S.lam0 n := (S.lam0 n).2
  have c1 : 0 ≤ (S.lam0 n : ℝ) * (I u - I s) := mul_nonneg hl b1
  have c2 : (S.lam0 n : ℝ) * (I u - I s) ≤ (S.lam0 n : ℝ) * (u - s) :=
    mul_le_mul_of_nonneg_left b2 hl
  nlinarith

/-! ### Orthogonality of martingale increments in `L²` -/

theorem mart_orth {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P) {s u : ℝ≥0}
    (hsu : s ≤ u) (hs : Integrable (fun ω => M s ω ^ 2) P)
    (hu : Integrable (fun ω => M u ω ^ 2) P) :
    ∫ ω, M u ω ^ 2 ∂P = ∫ ω, M s ω ^ 2 ∂P + ∫ ω, (M u ω - M s ω) ^ 2 ∂P := by
  have hIs : Integrable (M s) P := hM.integrable s
  have hIu : Integrable (M u) P := hM.integrable u
  have hprod : Integrable (fun ω => M s ω * M u ω) P := by
    refine Integrable.mono' (hs.add hu) (hIs.aestronglyMeasurable.mul hIu.aestronglyMeasurable)
      (Eventually.of_forall fun ω => ?_)
    show ‖M s ω * M u ω‖ ≤ M s ω ^ 2 + M u ω ^ 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (M s ω), abs_nonneg (M u ω), sq_abs (M s ω), sq_abs (M u ω),
      sq_nonneg (|M s ω| - |M u ω|)]
  have hcross : ∫ ω, M s ω * M u ω ∂P = ∫ ω, M s ω ^ 2 ∂P := by
    have h1 : P[M s * M u | F s] =ᵐ[P] M s * P[M u | F s] :=
      condExp_mul_of_stronglyMeasurable_left (hM.1 s) hprod hIu
    have h2 : P[M u | F s] =ᵐ[P] M s := hM.condExp_ae_eq hsu
    calc ∫ ω, M s ω * M u ω ∂P = ∫ ω, (P[M s * M u | F s]) ω ∂P :=
          (integral_condExp (F.le s)).symm
      _ = ∫ ω, M s ω ^ 2 ∂P := integral_congr_ae (by
          filter_upwards [h1, h2] with ω e1 e2
          rw [e1, Pi.mul_apply, e2]
          ring)
  have expand : (fun ω => (M u ω - M s ω) ^ 2) =
      fun ω => (M u ω ^ 2 - 2 * (M s ω * M u ω)) + M s ω ^ 2 := by
    funext ω; ring
  rw [expand, integral_add (f := fun ω => M u ω ^ 2 - 2 * (M s ω * M u ω))
    (g := fun ω => M s ω ^ 2) (hu.sub (hprod.const_mul 2)) hs,
    integral_sub (f := fun ω => M u ω ^ 2) (g := fun ω => 2 * (M s ω * M u ω)) hu
    (hprod.const_mul 2), integral_const_mul, hcross]
  ring

end Aux_RankBasedSDI_m2

open Aux_RankBasedSDI_m2 RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (n : ℕ) (i : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun ω => Mhat S n ω t i ^ 2) S.P ∧
      ∫ ω, Mhat S n ω t i ^ 2 ∂S.P ≤ (n : ℝ)⁻¹ * (S.lam0 n : ℝ) * t := by
  have := S.isProbability
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ ω (s : ℝ), Mhat S 0 ω s i = 0 := by
      intro ω s; simp [Mhat, Ahat, Phat]
    simp [h0]
  obtain ⟨F, -, hint, hmart, -⟩ := lemma_4_3 S n i
  set lam : ℝ := (S.lam0 n : ℝ) with hlam
  have hlam0 : 0 ≤ lam := (S.lam0 n).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- Poisson second moments of the increments of `A₀`
  have hpois : ∀ s u : ℝ, 0 ≤ s → s ≤ u →
      Integrable (fun ω => (S.A0 n ω u - S.A0 n ω s) ^ 2) S.P ∧
        ∫ ω, (S.A0 n ω u - S.A0 n ω s) ^ 2 ∂S.P = (lam * (u - s)) ^ 2 + lam * (u - s) := by
    intro s u hs hsu
    obtain ⟨h1, h2⟩ := poisson_sq ((S.A0_poisson n).2.2.2.2.2 s u hs hsu)
    refine ⟨h1, ?_⟩
    rw [h2, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith)]
  -- pathwise increment bound
  have hinc : ∀ s u : ℝ, 0 ≤ s → s ≤ u → ∀ᵐ ω ∂S.P, (Mhat S n ω u i - Mhat S n ω s i) ^ 2 ≤
      ((S.A0 n ω u - S.A0 n ω s) ^ 2 + (lam * (u - s)) ^ 2) / n := by
    intro s u hs hsu
    filter_upwards [S.routing n i] with ω hr
    exact mhat_incr_sq S hn i ω hr hs hsu
  have hM0 : ∀ᵐ ω ∂S.P, Mhat S n ω 0 i = 0 := by
    filter_upwards [S.routing n i] with ω hr
    have hA : S.A n i ω 0 = 0 := by
      rw [hr 0 le_rfl]
      unfold routedCount
      rw [(S.A0_poisson n).1 ω, Nat.floor_zero]
      simp
    simp [Mhat, Ahat, Phat, hA]
  -- integrability of the bounds and of the squares
  have hbint : ∀ s u : ℝ, 0 ≤ s → s ≤ u →
      Integrable (fun ω => ((S.A0 n ω u - S.A0 n ω s) ^ 2 + (lam * (u - s)) ^ 2) / n) S.P :=
    fun s u hs hsu => ((hpois s u hs hsu).1.add (integrable_const _)).div_const _
  have hbval : ∀ s u : ℝ, 0 ≤ s → s ≤ u →
      ∫ ω, ((S.A0 n ω u - S.A0 n ω s) ^ 2 + (lam * (u - s)) ^ 2) / n ∂S.P =
        (lam * (u - s) + 2 * (lam * (u - s)) ^ 2) / n := by
    intro s u hs hsu
    rw [integral_div, integral_add (hpois s u hs hsu).1 (integrable_const _), integral_const,
      (hpois s u hs hsu).2]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hsq : ∀ u : ℝ, 0 ≤ u → Integrable (fun ω => Mhat S n ω u i ^ 2) S.P := by
    intro u hu
    refine Integrable.mono' (hbint 0 u le_rfl hu)
      ((hint ⟨u, hu⟩).aestronglyMeasurable.pow 2) ?_
    filter_upwards [hinc 0 u le_rfl hu, hM0] with ω h1 h2
    rw [h2, sub_zero] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1
  have hincE : ∀ s u : ℝ, 0 ≤ s → s ≤ u →
      ∫ ω, (Mhat S n ω u i - Mhat S n ω s i) ^ 2 ∂S.P ≤
        (lam * (u - s) + 2 * (lam * (u - s)) ^ 2) / n := by
    intro s u hs hsu
    rw [← hbval s u hs hsu]
    refine integral_mono_ae ?_ (hbint s u hs hsu) (hinc s u hs hsu)
    refine Integrable.mono' (hbint s u hs hsu)
      (((hint ⟨u, hs.trans hsu⟩).sub (hint ⟨s, hs⟩)).aestronglyMeasurable.pow 2) ?_
    filter_upwards [hinc s u hs hsu] with ω h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1
  have horth : ∀ s u : ℝ, 0 ≤ s → s ≤ u →
      ∫ ω, Mhat S n ω u i ^ 2 ∂S.P = ∫ ω, Mhat S n ω s i ^ 2 ∂S.P +
        ∫ ω, (Mhat S n ω u i - Mhat S n ω s i) ^ 2 ∂S.P := fun s u hs hsu =>
    mart_orth (M := fun (r : ℝ≥0) ω => Mhat S n ω r i) hmart
      (s := ⟨s, hs⟩) (u := ⟨u, hs.trans hsu⟩) hsu (hsq s hs) (hsq u (hs.trans hsu))
  -- telescoping along a uniform partition
  have htel : ∀ m : ℕ, 0 < m →
      ∫ ω, Mhat S n ω t i ^ 2 ∂S.P ≤ (lam * t + 2 * lam ^ 2 * t ^ 2 / m) / n := by
    intro m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set h : ℝ := t / m with hh
    have hh0 : 0 ≤ h := by positivity
    have key : ∀ j : ℕ, ∫ ω, Mhat S n ω (j * h) i ^ 2 ∂S.P ≤
        j * ((lam * h + 2 * (lam * h) ^ 2) / n) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.cast_zero, zero_mul]
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (by
          filter_upwards [hM0] with ω h0
          rw [h0]; ring)]
        simp
      | succ j ih =>
        have hj0 : (0 : ℝ) ≤ j * h := by positivity
        have hjj : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h := by
          push_cast; nlinarith
        rw [horth _ _ hj0 hjj]
        have := hincE _ _ hj0 hjj
        have e : ((j + 1 : ℕ) : ℝ) * h - j * h = h := by push_cast; ring
        rw [e] at this
        push_cast at this ⊢
        linarith
    have hmt : (m : ℝ) * h = t := by rw [hh]; field_simp
    have := key m
    rw [hmt] at this
    refine this.trans (le_of_eq ?_)
    rw [hh]
    field_simp
  refine ⟨hsq t ht, ?_⟩
  have hT : Tendsto (fun m : ℕ => (lam * t + 2 * lam ^ 2 * t ^ 2 / ((m : ℝ) + 1)) / n) atTop
      (𝓝 ((lam * t + 2 * lam ^ 2 * t ^ 2 * 0) / n)) := by
    refine ((tendsto_const_nhds.add ?_).div_const _)
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 * lam ^ 2 * t ^ 2)
    refine this.congr fun m => ?_
    rw [mul_one_div]
  rw [mul_zero, add_zero] at hT
  have hle : ∫ ω, Mhat S n ω t i ^ 2 ∂S.P ≤ lam * t / n := by
    refine ge_of_tendsto' hT (fun m => ?_)
    have := htel (m + 1) (Nat.succ_pos m)
    push_cast at this
    exact this
  refine hle.trans (le_of_eq ?_)
  rw [hlam]
  ring
