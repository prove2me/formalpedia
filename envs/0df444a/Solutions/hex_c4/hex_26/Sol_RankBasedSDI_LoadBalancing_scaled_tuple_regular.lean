-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.scaled_tuple_regular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:37:10.630926+00:00
-- url     : https://prove2.me/submissions/99e777e0-b026-4617-b9ff-837842110ddc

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
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
open BellWilliams2001.ThresholdPolicy

namespace Aux_RankBasedSDI_reg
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

theorem phatSharp_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |PhatSharp H n ω u i - PhatSharp H n ω s i| ≤ H.lam0 * |u - s| := by
  set q : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω x) i) with hq
  set q' : ℝ → ℝ := fun x => S.p (rank (fun j => S.X n j ω (max x 0)) i) with hq'
  have hq'm : Measurable q' := by
    have h1 : Measurable (fun x : ℝ => fun j => S.X n j ω (max x 0)) :=
      measurable_pi_lambda _ fun j => cadlag_measurable_max _ (S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb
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
  have e : PhatSharp H n ω u i - PhatSharp H n ω s i = H.lam0 * ∫ x in s..u, q x := by
    simp only [PhatSharp]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_pos H.lam0_pos]
  refine mul_le_mul_of_nonneg_left ?_ H.lam0_pos.le
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this

theorem psum_mono (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j) {a b : ℕ} (h : a ≤ b) :
    ∑ j ∈ Finset.range a, z j ≤ ∑ j ∈ Finset.range b, z j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => hz _

/-- The potential service count is locally constant to the right. -/
theorem ps_right (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j) {t : ℝ} (ht : 0 ≤ t) {k : ℕ}
    (hk : potentialService z t = (k : ℕ∞)) :
    ∃ u > t, ∀ t' ∈ Set.Ico t u, potentialService z t' = (k : ℕ∞) := by
  have hsk : ∑ j ∈ Finset.range k, z j ≤ t := by
    by_contra hcon
    push Not at hcon
    rcases k with _ | k
    · simp at hcon; linarith
    · have : potentialService z t ≤ (k : ℕ∞) := by
        unfold potentialService
        refine iSup₂_le fun j hj => ?_
        by_contra hjk
        push Not at hjk
        have hjk' : k + 1 ≤ j := by exact_mod_cast Order.add_one_le_of_lt hjk
        linarith [psum_mono z hz hjk']
      rw [hk] at this
      exact absurd this (by norm_cast; omega)
  have hsk1 : t < ∑ j ∈ Finset.range (k + 1), z j := by
    by_contra hcon
    push Not at hcon
    have : ((k + 1 : ℕ) : ℕ∞) ≤ potentialService z t := by
      unfold potentialService
      exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : ∑ i ∈ Finset.range j, z i ≤ t) => (j : ℕ∞))
        (k + 1) hcon le_rfl
    rw [hk] at this
    exact absurd this (by norm_cast; omega)
  refine ⟨_, hsk1, fun t' ht' => le_antisymm ?_ ?_⟩
  · unfold potentialService
    refine iSup₂_le fun j hj => ?_
    by_contra hjk
    push Not at hjk
    have hjk' : k + 1 ≤ j := by exact_mod_cast Order.add_one_le_of_lt hjk
    linarith [psum_mono z hz hjk', ht'.2]
  · unfold potentialService
    exact le_iSup₂_of_le (f := fun (j : ℕ) (_ : ∑ i ∈ Finset.range j, z i ≤ t') => (j : ℕ∞))
      k (hsk.trans ht'.1) le_rfl

/-- Service times are almost surely nonnegative. -/
theorem Z_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ j, 0 ≤ S.Z n i j ω := by
  rw [ae_all_iff]
  intro j
  rcases j with _ | k
  · exact Filter.Eventually.of_forall fun ω => by
      rcases S.initial n i ω with h | h
      · exact h.2.ge
      · exact h.2.le
  · have hlaw := S.Z_law n i k
    have hm : MeasurableSet {x : ℝ | x < 0} := measurableSet_Iio
    have h0 : S.P {ω | S.Z n i (k + 1) ω < 0} = 0 := by
      rw [hlaw.measure_eq hm, Measure.map_apply (f := fun x : ℝ => x / S.mu n i) (by fun_prop) hm]
      have : (fun x : ℝ => x / S.mu n i) ⁻¹' {x | x < 0} = Set.Iio 0 := by
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · intro h
          by_contra h'
          push Not at h'
          exact absurd h (not_lt.2 (div_nonneg h' (S.mu_pos n i).le))
        · intro h
          exact div_neg_of_neg_of_pos h (S.mu_pos n i)
      rw [this]
      exact S.Φser_nonneg i
    rw [ae_iff]
    simpa only [not_le] using h0

theorem S_rc {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (i : Fin N) : ∀ᵐ ω ∂S.P, ∀ t : ℝ, 0 ≤ t →
      ContinuousWithinAt (S.S n i ω) (Set.Ici t) t := by
  filter_upwards [S.service n i, Z_nonneg S n i] with ω hserv hz t ht
  obtain ⟨k, hSk, hpk⟩ := hserv t ht
  obtain ⟨u, hu, hconst⟩ := ps_right (fun j => S.Z n i j ω) hz ht hpk
  have heq : S.S n i ω =ᶠ[𝓝[Set.Ici t] t] fun _ => (k : ℝ) := by
    filter_upwards [Ico_mem_nhdsGE hu] with t' ht'
    obtain ⟨k', hSk', hpk'⟩ := hserv t' (ht.trans ht'.1)
    rw [hconst t' ht', Nat.cast_inj] at hpk'
    rw [hSk', hpk']
  exact (continuousWithinAt_const (b := (k : ℝ))).congr_of_eventuallyEq heq hSk


/-! ### Càdlàg closure lemmas -/

theorem cadlag_add {f g : ℝ → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) : IsCadlag (f + g) :=
  ⟨fun t ht => (hf.1 t ht).add (hg.1 t ht), fun t ht => by
    obtain ⟨a, ha⟩ := hf.2 t ht; obtain ⟨b, hb⟩ := hg.2 t ht; exact ⟨a + b, ha.add hb⟩⟩

theorem cadlag_sub {f g : ℝ → ℝ} (hf : IsCadlag f) (hg : IsCadlag g) : IsCadlag (f - g) :=
  ⟨fun t ht => (hf.1 t ht).sub (hg.1 t ht), fun t ht => by
    obtain ⟨a, ha⟩ := hf.2 t ht; obtain ⟨b, hb⟩ := hg.2 t ht; exact ⟨a - b, ha.sub hb⟩⟩

theorem cadlag_div_const {f : ℝ → ℝ} (hf : IsCadlag f) (c : ℝ) : IsCadlag (fun t => f t / c) :=
  ⟨fun t ht => (hf.1 t ht).div_const c, fun t ht => by
    obtain ⟨a, ha⟩ := hf.2 t ht; exact ⟨a / c, ha.div_const c⟩⟩

theorem cadlag_of_cont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) : IsCadlag f := by
  refine ⟨fun t ht => (hf t ht).mono (Set.Ici_subset_Ici.2 ht), fun t ht => ⟨f t, ?_⟩⟩
  have hc : ContinuousAt f t := hf.continuousAt (Ici_mem_nhds ht)
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

theorem cadlag_linear (c : ℝ) : IsCadlag (fun t => c * t) :=
  cadlag_of_cont (continuous_const.mul continuous_id).continuousOn

theorem cadlag_of_mono {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici 0))
    (hrc : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt f (Set.Ici t) t) : IsCadlag f := by
  refine ⟨hrc, fun t ht => ?_⟩
  have hg : Monotone (fun s => f (max s 0)) := fun a b hab =>
    hm (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max hab le_rfl)
  refine ⟨_, (hg.tendsto_nhdsLT t).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  simp only [max_eq_left hs.1.le]

theorem cadlag_append {a b : ℕ} (f : ℝ → Fin a → ℝ) (g : ℝ → Fin b → ℝ)
    (hf : ∀ i, IsCadlag (fun t => f t i)) (hg : ∀ i, IsCadlag (fun t => g t i)) :
    ∀ i, IsCadlag (fun t => Fin.append (f t) (g t) i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact hf j
  · simp only [Fin.append_right]; exact hg j

theorem meas_append {Ω : Type*} [MeasurableSpace Ω] {a b : ℕ} (f : Ω → Fin a → ℝ)
    (g : Ω → Fin b → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => Fin.append (f ω) (g ω)) := by
  refine measurable_pi_lambda _ fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]; exact (measurable_pi_apply j).comp hf
  · simp only [Fin.append_right]; exact (measurable_pi_apply j).comp hg

/-- Primitive of a function bounded by `1` that agrees on `[0,∞)` with a measurable function. -/
theorem prim_lip (q q' : ℝ → ℝ) (hq' : Measurable q') (heq : ∀ s, 0 ≤ s → q s = q' s)
    (hb : ∀ s, |q' s| ≤ 1) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |(∫ x in (0 : ℝ)..u, q x) - ∫ x in (0 : ℝ)..s, q x| ≤ |u - s| := by
  have hII : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable q volume a b := by
    intro a b ha hb'
    have hsub : Set.uIcc a b ⊆ Set.Ici 0 := fun x hx =>
      Set.mem_Ici.2 (le_trans (le_min ha hb') hx.1)
    have h1 : IntegrableOn q' (Set.uIcc a b) := by
      refine Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
        hq'.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]; exact hb x
    have h2 : IntegrableOn q (Set.uIcc a b) :=
      h1.congr_fun (fun x hx => (heq x (hsub hx)).symm) measurableSet_uIcc
    exact h2.intervalIntegrable
  rw [intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x hx => by
      have hx0 : 0 ≤ x := by
        rcases Set.mem_uIoc.1 hx with h | h
        · linarith [h.1]
        · linarith [h.1]
      rw [Real.norm_eq_abs, heq x hx0]; exact hb x)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this

theorem cont_of_lip {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u → |f u - f s| ≤ c * |u - s|) :
    ContinuousOn f (Set.Ici 0) := by
  intro t ht
  rw [Metric.continuousWithinAt_iff]
  intro e he
  refine ⟨e / (|c| + 1), by positivity, fun u hu hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  have h1 := h t u ht hu
  have h2 : c * |u - t| ≤ (|c| + 1) * |u - t| :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (abs_nonneg _)
  have h3 : (|c| + 1) * |u - t| < e := by
    rw [lt_div_iff₀ (by positivity)] at hd; linarith
  linarith

/-- Joint measurability of a càdlàg process evaluated at `max s 0`. -/
theorem joint_meas {Ω : Type*} [MeasurableSpace Ω] (Xp : Ω → ℝ → ℝ)
    (hm : ∀ s, Measurable (fun ω => Xp ω s)) (hc : ∀ ω, IsCadlag (Xp ω)) :
    Measurable (fun p : Ω × ℝ => Xp p.1 (max p.2 0)) := by
  set g : ℕ → ℝ → ℝ := fun n s => ((⌊((n : ℝ) + 1) * s⌋₊ : ℝ) + 1) / ((n : ℝ) + 1) with hg
  have hgm : ∀ n, Measurable (fun p : Ω × ℝ => Xp p.1 (g n p.2)) := by
    intro n
    have hH : Measurable (fun q : Ω × ℕ => Xp q.1 (((q.2 : ℝ) + 1) / ((n : ℝ) + 1))) :=
      measurable_from_prod_countable_left fun k => by
        simpa only using hm (((k : ℝ) + 1) / ((n : ℝ) + 1))
    exact hH.comp (measurable_fst.prodMk
      (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))
  refine measurable_of_tendsto_metrizable hgm ?_
  rw [tendsto_pi_nhds]
  rintro ⟨ω, s⟩
  have hc' := (hc ω).1 (max s 0) (le_max_right _ _)
  refine hc'.tendsto.comp ?_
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

theorem phatSharp_meas {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {S : LoadBalancingSequence Ω N}
    (H : HeavyTraffic S) (n : ℕ) (t : ℝ≥0) : Measurable (fun ω => PhatSharp H n ω t) := by
  refine measurable_pi_lambda _ fun i => ?_
  set f : Ω × ℝ → ℝ := fun p => S.p (rank (fun j => S.X n j p.1 (max p.2 0)) i) with hf
  have hfm : Measurable f := by
    have h1 : Measurable (fun p : Ω × ℝ => fun j => S.X n j p.1 (max p.2 0)) :=
      measurable_pi_lambda _ fun j =>
        joint_meas (fun ω s => S.X n j ω s) (fun s => S.X_measurable n j s)
          (fun ω => S.X_cadlag n j ω)
    exact (measurable_of_countable S.p).comp ((meas_rank i).comp h1)
  have hint : Measurable (fun ω => ∫ s, f (ω, s) ∂(volume.restrict (Set.Ioc (0 : ℝ) t))) :=
    (hfm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) t))).measurable
  have heq : (fun ω => PhatSharp H n ω t i) =
      fun ω => H.lam0 * ∫ s, f (ω, s) ∂(volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    funext ω
    simp only [PhatSharp]
    congr 1
    rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    simp only [hf, max_eq_left hs.1.le]
  rw [heq]
  exact measurable_const.mul hint

end Aux_RankBasedSDI_reg

open Aux_RankBasedSDI_reg RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (n : ℕ) :
    (∀ t : ℝ≥0, Measurable (fun ω => Fin.append (Fin.append (Fin.append (Fin.append
      (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t)) (PhatSharp H n ω t))) ∧
    ∀ᵐ ω ∂S.P, ∀ i : Fin (N + N + N + N + N), IsCadlag (fun t => Fin.append (Fin.append
      (Fin.append (Fin.append (Xhat S n ω t) (Lhat S n ω t)) (Ehat S n ω t)) (Shat S n ω t))
      (PhatSharp H n ω t) i) := by
  constructor
  · intro t
    refine meas_append _ _ (meas_append _ _ (meas_append _ _ (meas_append _ _ ?_ ?_) ?_) ?_)
      (phatSharp_meas H n t)
    · exact measurable_pi_lambda _ fun i => (S.X_measurable n i t).div_const _
    · exact measurable_pi_lambda _ fun i =>
        (measurable_const.mul (measurable_const.sub (S.T_measurable n i t))).div_const _
    · exact measurable_pi_lambda _ fun i =>
        ((S.E_measurable n i t).sub measurable_const).div_const _
    · exact measurable_pi_lambda _ fun i =>
        ((S.S_measurable n i t).sub measurable_const).div_const _
  · have hbusy : ∀ᵐ ω ∂S.P, ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
        S.T n i ω t = ∫ s in (0 : ℝ)..t, if 0 < S.X n i ω s then (1 : ℝ) else 0 :=
      ae_all_iff.2 fun i => S.busy n i
    have hserv : ∀ᵐ ω ∂S.P, ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
        ∃ k : ℕ, S.S n i ω t = k ∧ potentialService (fun j => S.Z n i j ω) t = (k : ℕ∞) :=
      ae_all_iff.2 fun i => S.service n i
    have hSrc : ∀ᵐ ω ∂S.P, ∀ i : Fin N, ∀ t : ℝ, 0 ≤ t →
        ContinuousWithinAt (S.S n i ω) (Set.Ici t) t := ae_all_iff.2 fun i => S_rc S n i
    filter_upwards [hbusy, hserv, hSrc] with ω hb hs hsrc
    refine cadlag_append _ _ (cadlag_append _ _ (cadlag_append _ _ (cadlag_append _ _ ?_ ?_) ?_)
      ?_) ?_
    · intro i
      exact cadlag_div_const (S.X_cadlag n i ω) _
    · intro i
      refine cadlag_of_cont ?_
      have hT : ContinuousOn (S.T n i ω) (Set.Ici 0) := by
        have hF := cont_of_lip (f := fun t => ∫ s in (0 : ℝ)..t,
          if 0 < S.X n i ω s then (1 : ℝ) else 0) (c := 1) (fun s u hs0 hu0 => by
            rw [one_mul]
            refine prim_lip _ (fun x => if 0 < S.X n i ω (max x 0) then (1 : ℝ) else 0) ?_
              (fun x hx => by simp only [max_eq_left hx]) (fun x => ?_) s u hs0 hu0
            · exact Measurable.ite (measurableSet_lt measurable_const
                (cadlag_measurable_max _ (S.X_cadlag n i ω))) measurable_const measurable_const
            · split_ifs <;> simp)
        exact hF.congr fun t ht => hb i t ht
      simp only [Lhat]
      exact ((continuousOn_const.mul (continuousOn_id.sub hT)).div_const _)
    · intro i
      have hP := S.E_poisson n i
      simp only [Ehat]
      exact cadlag_div_const (cadlag_sub (cadlag_of_mono (hP.2.2.1 ω) (hP.2.2.2.1 ω))
        (cadlag_linear _)) _
    · intro i
      simp only [Shat]
      have hmono : MonotoneOn (S.S n i ω) (Set.Ici 0) := by
        intro a ha b hb' hab
        obtain ⟨ka, hka, hpa⟩ := hs i a ha
        obtain ⟨kb, hkb, hpb⟩ := hs i b hb'
        have : potentialService (fun j => S.Z n i j ω) a ≤
            potentialService (fun j => S.Z n i j ω) b := by
          unfold potentialService
          exact iSup_mono fun k => iSup_mono' fun h => ⟨h.trans hab, le_rfl⟩
        rw [hpa, hpb, Nat.cast_le] at this
        rw [hka, hkb]; exact_mod_cast this
      exact cadlag_div_const (cadlag_sub (cadlag_of_mono hmono (hsrc i))
        (cadlag_linear _)) _
    · intro i
      exact cadlag_of_cont (cont_of_lip (c := H.lam0) fun s u hs0 hu0 =>
        phatSharp_lip H n ω i s u hs0 hu0)
