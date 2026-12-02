-- Prove2me | solution 1 for RankBasedSDI.LoadBalancing.lemma_4_4_ii_arrival_fclt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:35:38.758054+00:00
-- url     : https://prove2.me/submissions/ae5a2eaa-b1b6-4144-9887-a6a989e38f1a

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
import Definitions.hex_aa.hex_8d.Def_ManyServerQED_Scheduling_Model
import Theorems.hex_97.hex_14.Thm_ManyServerQED_Scheduling_poisson_rows_centered_finite_observation_limit
import Theorems.hex_ae.hex_ad.Thm_ManyServerQED_Scheduling_poisson_rows_centered_interval_modulus_bound
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Aux_RankBasedSDI_l44
open RankBasedSDI.LoadBalancing BellWilliams2001.ThresholdPolicy

variable {N : ℕ}

theorem mono_leftlim' {f : ℝ → ℝ} (hf : MonotoneOn f (Set.Ici 0)) {t : ℝ} (ht : 0 < t) :
    ∃ l, Tendsto f (𝓝[<] t) (𝓝 l) := by
  have hg : Monotone (fun u => f (max u 0)) := fun u v huv =>
    hf (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
      (max_le_max huv le_rfl)
  refine ⟨_, (hg.tendsto_nhdsLT t).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with u hu
  simp only [max_eq_left hu.1.le]

/-- Our Poisson processes, time-changed by `s ↦ c s`, are Poisson processes in the sense of
`ManyServerQED.Scheduling`. -/
theorem poisson_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {rate : ℝ≥0}
    {Np : Ω → ℝ → ℝ} (h : RankBasedSDI.LoadBalancing.IsPoissonProcess P rate Np)
    (hmeas : ∀ t, Measurable fun ω => Np ω t) {c : ℝ} (hc : 0 ≤ c) :
    ManyServerQED.Scheduling.IsPoissonProcess P (fun ω s => Np ω (c * s)) (rate * c) where
  rate_nonneg := mul_nonneg rate.2 hc
  zero ω := by simp [h.1 ω]
  nat_valued ω t ht := h.2.1 ω (c * t) (mul_nonneg hc ht)
  mono ω := fun s hs t ht hst => h.2.2.1 ω (Set.mem_Ici.2 (mul_nonneg hc hs))
    (Set.mem_Ici.2 (mul_nonneg hc ht)) (mul_le_mul_of_nonneg_left hst hc)
  cadlag ω := by
    refine ⟨fun t ht => ?_, fun t ht => mono_leftlim' (fun s hs t' ht' hst =>
      h.2.2.1 ω (Set.mem_Ici.2 (mul_nonneg hc hs)) (Set.mem_Ici.2 (mul_nonneg hc ht'))
        (mul_le_mul_of_nonneg_left hst hc)) ht⟩
    have h1 := h.2.2.2.1 ω (c * t) (mul_nonneg hc ht)
    exact h1.comp (continuous_const.mul continuous_id).continuousWithinAt
      fun s hs => mul_le_mul_of_nonneg_left hs hc
  meas t := hmeas (c * t)
  indep_incr m s hs0 hs := by
    have hnn : ∀ j, 0 ≤ c * s j := fun j => mul_nonneg hc (hs0.trans (hs (Fin.zero_le j)))
    have hmono : Monotone (fun j => (⟨c * s j, hnn j⟩ : ℝ≥0)) := fun a b hab => by
      show c * s a ≤ c * s b
      exact mul_le_mul_of_nonneg_left (hs hab) hc
    exact h.2.2.2.2.1 m _ hmono
  law s t hs hst j := by
    have hl := (h.2.2.2.2.2 (c * s) (c * t) (mul_nonneg hc hs)
      (mul_le_mul_of_nonneg_left hst hc)).map_eq
    have hmX : Measurable fun ω => Np ω (c * t) - Np ω (c * s) := (hmeas _).sub (hmeas _)
    have : P {ω | Np ω (c * t) - Np ω (c * s) = j} =
        (P.map fun ω => Np ω (c * t) - Np ω (c * s)) {(j : ℝ)} := by
      rw [Measure.map_apply hmX (measurableSet_singleton _)]; rfl
    rw [this, hl, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    have hpre : (fun k : ℕ => (k : ℝ)) ⁻¹' {(j : ℝ)} = {j} := by
      ext k; simp
    rw [hpre]
    congr 2
    rw [← mul_sub, show (rate : ℝ) * c * (t - s) = rate * (c * (t - s)) by ring,
      Real.toNNReal_mul (NNReal.coe_nonneg rate), Real.toNNReal_coe]

/-- `λⁿ / n → λ` from (2.9). -/
theorem rate_ratio {a : ℕ → ℝ} {l lhat : ℝ}
    (h : Tendsto (fun n : ℕ => (a n - n * l) / Real.sqrt n) atTop (𝓝 lhat)) :
    Tendsto (fun n : ℕ => a n / n) atTop (𝓝 l) := by
  have hs : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      tendsto_natCast_atTop_atTop
    refine this.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hp := (h.mul hs).add_const l
  rw [mul_zero, zero_add] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn'.le
  have hsq0 : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  rw [Real.sq_sqrt hn'.le]; ring

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Some system has a positive arrival rate at server `i`. -/
theorem exists_pos_rate (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N) :
    ∃ n0, 0 < (S.lam n0 i : ℝ) := by
  have h := rate_ratio (H.tendsto_lamHat i)
  obtain ⟨n0, hn0⟩ := (h.eventually (lt_mem_nhds (H.lam_pos i))).exists_forall_of_atTop
  refine ⟨max n0 1, ?_⟩
  have := hn0 (max n0 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < (max n0 1 : ℕ) := by exact_mod_cast (lt_of_lt_of_le one_pos (le_max_right n0 1))
  by_contra hc
  push Not at hc
  have : (S.lam (max n0 1) i : ℝ) / (max n0 1 : ℕ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc hpos.le
  linarith

/-- Finite-dimensional convergence of a centered arrival stream `Êⁿᵢ`. -/
theorem poisson_stream_fdd (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω)
    {q : ℕ} (τ : Fin q → ℝ) (hτ : ∀ j, 0 ≤ τ j) :
    haveI := S.isProbability
    TendstoInDistribution (fun (n : ℕ) ω j => Ehat S n ω (τ j) i) atTop
      (fun ω j => Real.sqrt (H.lam i) * B (τ j).toNNReal ω) (fun _ => S.P) P' := by
  haveI := S.isProbability
  obtain ⟨n0, hn0⟩ := exists_pos_rate S H i
  have hconv := rate_ratio (H.tendsto_lamHat i)
  have h0 := poisson_conv (S.E_poisson n0 i) (S.E_measurable n0 i)
    (show (0 : ℝ) ≤ 1 / (S.lam n0 i : ℝ) by positivity)
  rw [mul_one_div_cancel hn0.ne'] at h0
  have hconv' : Tendsto (fun n : ℕ => (S.lam n i : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (H.lam i)) :=
    hconv.congr fun n => div_eq_mul_one_div _ _
  have h := ManyServerQED.Scheduling.poisson_rows_centered_finite_observation_limit
    (P := S.P) (P₀ := S.P) (P' := P')
    (fun (n : ℕ) ω s => S.E n i ω ((1 / (n : ℝ)) * s)) (fun n => (S.lam n i : ℝ) * (1 / n))
    (fun n => poisson_conv (S.E_poisson n i) (S.E_measurable n i) (by positivity))
    (H.lam i) (H.lam_pos i).le hconv'
    (fun ω s => S.E n0 i ω ((1 / (S.lam n0 i : ℝ)) * s)) h0
    hB hBc τ hτ
  refine h.congr (fun n => Eventually.of_forall fun ω => ?_) EventuallyEq.rfl
  funext j
  unfold Ehat
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    congr 1
    rw [show 1 / (n : ℝ) * (n * τ j) = τ j by field_simp]
    field_simp

/-- Asymptotic modulus bound for a centered arrival stream `Êⁿᵢ`. -/
theorem poisson_stream_mod (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω)
    (T : ℕ) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Ehat S n ω s i - Ehat S n ω t i|} ≤ ENNReal.ofReal η := by
  haveI := S.isProbability
  obtain ⟨n0, hn0⟩ := exists_pos_rate S H i
  have hconv := rate_ratio (H.tendsto_lamHat i)
  have h0 := poisson_conv (S.E_poisson n0 i) (S.E_measurable n0 i)
    (show (0 : ℝ) ≤ 1 / (S.lam n0 i : ℝ) by positivity)
  rw [mul_one_div_cancel hn0.ne'] at h0
  have hconv' : Tendsto (fun n : ℕ => (S.lam n i : ℝ) * (1 / (n : ℝ))) atTop (𝓝 (H.lam i)) :=
    hconv.congr fun n => div_eq_mul_one_div _ _
  obtain ⟨δ, hδ, hev⟩ := ManyServerQED.Scheduling.poisson_rows_centered_interval_modulus_bound
    (P := S.P) (P₀ := S.P) (P' := P')
    (fun (n : ℕ) ω s => S.E n i ω ((1 / (n : ℝ)) * s)) (fun n => (S.lam n i : ℝ) * (1 / n))
    (fun n => poisson_conv (S.E_poisson n i) (S.E_measurable n i) (by positivity))
    (H.lam i) (H.lam_pos i).le hconv'
    (fun ω s => S.E n0 i ω ((1 / (S.lam n0 i : ℝ)) * s)) h0
    hB hBc T ε η hε hη
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev] with n hn
  convert hn using 3
  ext ω
  have hE : ∀ s, Ehat S n ω s i = (S.E n i ω (1 / (n : ℝ) * ((n : ℝ) * s)) -
      (n : ℝ) * ((S.lam n i : ℝ) * (1 / (n : ℝ))) * s) / Real.sqrt n := by
    intro s
    unfold Ehat
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      congr 1
      rw [show 1 / (n : ℝ) * (n * s) = s by field_simp]
      field_simp
  simp only [Set.mem_setOf_eq, hE]

end Aux_RankBasedSDI_l44

open RankBasedSDI.LoadBalancing in
theorem solution {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (S : LoadBalancingSequence Ω N) (H : HeavyTraffic S) (i : Fin N)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsBrownianReal B P') (hBc : ∀ ω, Continuous fun t => B t ω) :
    haveI := S.isProbability
    (∀ (q : ℕ) (τ : Fin q → ℝ), (∀ j, 0 ≤ τ j) →
      TendstoInDistribution (fun (n : ℕ) ω j => Ehat S n ω (τ j) i) atTop
        (fun ω j => Real.sqrt (H.lam i) * B (τ j).toNNReal ω) (fun _ => S.P) P') ∧
    (∀ (T : ℕ) (ε η : ℝ), 0 < ε → 0 < η → ∃ δ > 0, ∀ᶠ n in atTop,
      S.P {ω | ∃ s ∈ Icc (0 : ℝ) (T : ℝ), ∃ t ∈ Icc (0 : ℝ) (T : ℝ), |s - t| ≤ δ ∧
        ε ≤ |Ehat S n ω s i - Ehat S n ω t i|} ≤ ENNReal.ofReal η) :=
  ⟨fun _ τ hτ => Aux_RankBasedSDI_l44.poisson_stream_fdd S H i hB hBc τ hτ,
   fun T ε η hε hη => Aux_RankBasedSDI_l44.poisson_stream_mod S H i hB hBc T ε η hε hη⟩
