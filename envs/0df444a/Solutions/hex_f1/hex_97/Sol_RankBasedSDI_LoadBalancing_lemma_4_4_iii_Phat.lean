-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_iii_Phat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:46:27.730286+00:00
-- url     : https://prove2.me/submissions/88dab611-68bc-420d-b9f6-c9ad2fffbdb9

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

namespace Aux_RankBasedSDI_Phat
open RankBasedSDI.LoadBalancing

/-- A càdlàg path, frozen at its value at time zero for negative times, is Borel measurable. -/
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

/-- The Lipschitz estimate for the scaled routing compensator on the nonnegative half-line. -/
theorem phat_lip {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (S : LoadBalancingSequence Ω N)
    (n : ℕ) (ω : Ω) (i : Fin N) (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    |Phat S n ω u i - Phat S n ω s i| ≤ ((S.lam0 n : ℝ) / Real.sqrt n) * |u - s| := by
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
  have e : Phat S n ω u i - Phat S n ω s i =
      ((S.lam0 n : ℝ) / Real.sqrt n) * ∫ x in s..u, q x := by
    simp only [Phat]
    rw [← mul_sub]
    congr 1
    exact intervalIntegral.integral_interval_sub_left (hII 0 u le_rfl hu) (hII 0 s le_rfl hs)
  rw [e, abs_mul, abs_of_nonneg (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _))
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := u) (C := 1)
    (f := q) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (S.p_nonneg _)]
      exact p_le_one S _)
  rw [Real.norm_eq_abs, one_mul] at this
  exact this

end Aux_RankBasedSDI_Phat

open RankBasedSDI.LoadBalancing Aux_RankBasedSDI_Phat in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) :
    IsCTight S.P (Phat S) := by
  set c : ℝ := H.lam0 + 1 with hc
  have hc0 : 0 < c := by have := H.lam0_pos; linarith
  have hev : ∀ᶠ n in atTop, (S.lam0 n : ℝ) / Real.sqrt n < c :=
    H.tendsto_lam0Hat.eventually (gt_mem_nhds (by linarith))
  have hnn : ∀ n : ℕ, 0 ≤ (S.lam0 n : ℝ) / Real.sqrt n :=
    fun n => div_nonneg (NNReal.coe_nonneg _) (Real.sqrt_nonneg _)
  have hP0 : ∀ n ω i, Phat S n ω 0 i = 0 := by
    intro n ω i; simp [Phat]
  -- pathwise bound on increments for large 
  have hinc : ∀ n, (S.lam0 n : ℝ) / Real.sqrt n < c → ∀ ω (u s : ℝ), 0 ≤ u → 0 ≤ s →
      ∑ i, |Phat S n ω u i - Phat S n ω s i| ≤ N * c * |u - s| := by
    intro n hn ω u s hu hs
    calc ∑ i, |Phat S n ω u i - Phat S n ω s i| ≤ ∑ _i : Fin N, c * |u - s| := by
          refine Finset.sum_le_sum fun i _ => (phat_lip S n ω i s u hs hu).trans ?_
          exact mul_le_mul_of_nonneg_right hn.le (abs_nonneg _)
      _ = N * c * |u - s| := by simp; ring
  constructor
  · intro t ht η hη
    refine ⟨N * c * t, ?_⟩
    filter_upwards [hev] with n hn
    have : {ω | ENNReal.ofReal (N * c * t) < supDist (Phat S n ω) (fun _ _ => 0) t} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
      have h := hinc n hn ω s 0 hs.1 le_rfl
      simp only [hP0, sub_zero] at h ⊢
      rw [abs_of_nonneg hs.1] at h
      calc ∑ i, |Phat S n ω s i| ≤ N * c * s := h
        _ ≤ N * c * t := by
          have : (0 : ℝ) ≤ N * c := by positivity
          nlinarith [hs.2]
    rw [this, measure_empty]
    exact zero_le'
  · intro t ht ε hε η hη
    refine ⟨ε / (N * c + 1), by positivity, ?_⟩
    filter_upwards [hev] with n hn
    have : {ω | ENNReal.ofReal ε < modulus (Phat S n ω) t (ε / (N * c + 1))} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      refine iSup_le fun u => iSup_le fun s => iSup_le fun h => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hu, hs, hus⟩ := h
      refine (hinc n hn ω u s hu.1 hs.1).trans ?_
      have hNc : (0 : ℝ) ≤ N * c := by positivity
      calc (N : ℝ) * c * |u - s| ≤ N * c * (ε / (N * c + 1)) :=
            mul_le_mul_of_nonneg_left hus hNc
        _ ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
    rw [this, measure_empty]
    exact zero_le'
