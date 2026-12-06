-- Prove2me | solution 1 for LPAllocRM.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:47:24.02966+00:00
-- url     : https://prove2.me/submissions/a28c4624-e321-4ff6-8736-cd3e3f0dd197

import Mathlib
import Definitions.hex_5e.hex_fc.Def_LPAllocRM_IsLPOptimal
import Definitions.hex_3d.hex_ee.Def_LPAllocRM_IsScaledFamily
import Definitions.hex_49.hex_f0.Def_LPAllocRM_lpPolicy
import Definitions.hex_4a.hex_b4.Def_LPAllocRM_revenue
import Definitions.hex_97.hex_3c.Def_LPAllocRM_value
import Definitions.hex_f8.hex_49.Def_LPAllocRM_Admissible
open MeasureTheory Filter Topology Matrix

namespace LPAllocRM
/-- Cutoff `g_R(x) = min 1 (max 0 (‖x‖ - R))`: `0` on the ball of radius `R`, `1` outside `R + 1`. -/
noncomputable def p1_cutoff {n : ℕ} (R : ℝ) : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (‖x‖ - R)), by fun_prop⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min 1 (max 0 (‖x‖ - R)) := le_min zero_le_one (le_max_left _ _)
      have h2 : min 1 (max 0 (‖x‖ - R)) ≤ 1 := min_le_left _ _
      have h3 : 0 ≤ min 1 (max 0 (‖y‖ - R)) := le_min zero_le_one (le_max_left _ _)
      have h4 : min 1 (max 0 (‖y‖ - R)) ≤ 1 := min_le_left _ _
      rw [abs_le]; constructor <;> linarith)

lemma p1_cutoff_apply {n : ℕ} (R : ℝ) (x : Fin n → ℝ) :
    p1_cutoff R x = min 1 (max 0 (‖x‖ - R)) := rfl

lemma p1_core {n : ℕ} (ν : ℕ+ → ProbabilityMeasure (Fin n → ℝ)) (ν' : ProbabilityMeasure (Fin n → ℝ))
    (hν : Tendsto ν atTop (𝓝 ν'))
    {h : ℕ+ → (Fin n → ℝ) → ℝ} (hmeas : ∀ k, Measurable (h k))
    {hlim : (Fin n → ℝ) → ℝ} (hcont : Continuous hlim)
    (hunif : ∀ K : Set (Fin n → ℝ), IsCompact K → TendstoUniformlyOn h hlim atTop K)
    (F : ℝ → ℝ) (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M) (L : NNReal) (hL : LipschitzWith L F) :
    Tendsto (fun k => ∫ x, F (h k x) ∂(ν k : Measure (Fin n → ℝ)))
      atTop (𝓝 (∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ)))) := by
  have hFc : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := le_trans dist_nonneg (hM 0 0)
  have hbd : ∀ y, ‖F y‖ ≤ ‖F 0‖ + M := by
    intro y
    have := hM y 0
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (F y) (F 0)
    simp only [Real.norm_eq_abs]; linarith
  -- the bounded continuous function `F ∘ hlim`
  let G : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => F (hlim x), hFc.comp hcont⟩ M
      (fun x y => hM _ _)
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) G
  -- the tail of `ν'` is small
  have htail : Tendsto (fun N : ℕ => ∫ x, p1_cutoff (N : ℝ) x ∂(ν' : Measure (Fin n → ℝ)))
      atTop (𝓝 0) := by
    have : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂(ν' : Measure (Fin n → ℝ)) := by simp
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun N => ?_)
      (integrable_const _) (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (p1_cutoff (N : ℝ)).continuous.aestronglyMeasurable
    · rw [p1_cutoff_apply, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_min (zero_le_one' ℝ) (le_max_left 0 (‖x‖ - (N : ℝ)))]
      · exact min_le_left _ _
    · obtain ⟨N0, hN0⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N0] with N hN
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      rw [p1_cutoff_apply, max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (4 * (M + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.mp htail) δ hδpos).exists
  rw [Real.dist_eq, sub_zero] at hN
  have hNlt : ∫ x, p1_cutoff (N : ℝ) x ∂(ν' : Measure (Fin n → ℝ)) < δ := (le_abs_self _).trans_lt hN
  have hcut := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (p1_cutoff (N : ℝ))
  set η : ℝ := ε / (4 * ((L : ℝ) + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) ((N : ℝ) + 1)) :=
    isCompact_closedBall _ _
  have hU := (Metric.tendstoUniformlyOn_iff.mp (hunif _ hK)) η hηpos
  filter_upwards [hU, hcut.eventually_lt_const hNlt, (Metric.tendsto_nhds.mp hG) (ε / 4)
    (by positivity)] with k hk1 hk2 hk3
  rw [Real.dist_eq] at hk3 ⊢
  simp only [G, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] at hk3
  set μk : Measure (Fin n → ℝ) := (ν k : Measure (Fin n → ℝ))
  have hint1 : Integrable (fun x => F (h k x)) μk :=
    Integrable.of_bound (hFc.comp_aestronglyMeasurable (hmeas k).aestronglyMeasurable)
      (‖F 0‖ + M) (ae_of_all _ fun x => hbd _)
  have hint2 : Integrable (fun x => F (hlim x)) μk :=
    Integrable.of_bound (hFc.comp hcont).aestronglyMeasurable (‖F 0‖ + M)
      (ae_of_all _ fun x => hbd _)
  have hintc : Integrable (fun x => p1_cutoff (N : ℝ) x) μk :=
    (p1_cutoff (N : ℝ)).integrable μk
  have hpt : ∀ x, ‖F (h k x) - F (hlim x)‖ ≤ (L : ℝ) * η + M * p1_cutoff (N : ℝ) x := by
    intro x
    have hc0 : 0 ≤ p1_cutoff (N : ℝ) x := le_min zero_le_one (le_max_left _ _)
    by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) ((N : ℝ) + 1)
    · have h1 := hk1 x hx
      have h2 : ‖F (h k x) - F (hlim x)‖ ≤ (L : ℝ) * dist (h k x) (hlim x) := by
        rw [← dist_eq_norm]; exact hL.dist_le_mul _ _
      rw [dist_comm] at h1
      have : (L : ℝ) * dist (h k x) (hlim x) ≤ (L : ℝ) * η :=
        mul_le_mul_of_nonneg_left h1.le L.2
      nlinarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hc1 : p1_cutoff (N : ℝ) x = 1 := by
        rw [p1_cutoff_apply, max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hc1, ← dist_eq_norm]
      have := hM (h k x) (hlim x)
      have : 0 ≤ (L : ℝ) * η := mul_nonneg L.2 hηpos.le
      linarith
  have hdiff : |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂μk| ≤
      (L : ℝ) * η + M * ∫ x, p1_cutoff (N : ℝ) x ∂μk := by
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ x, F (h k x) - F (hlim x) ∂μk‖
        ≤ ∫ x, ((L : ℝ) * η + M * p1_cutoff (N : ℝ) x) ∂μk :=
          norm_integral_le_of_norm_le ((integrable_const _).add (hintc.const_mul M))
            (ae_of_all _ hpt)
      _ = (L : ℝ) * η + M * ∫ x, p1_cutoff (N : ℝ) x ∂μk := by
          rw [integral_add (integrable_const _) (hintc.const_mul M), integral_const,
            integral_const_mul]
          simp [μk]
  have hLη : (L : ℝ) * η < ε / 4 := by
    rw [hη]
    have hL0 : (0 : ℝ) ≤ L := L.2
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hMδ : M * ∫ x, p1_cutoff (N : ℝ) x ∂μk ≤ ε / 4 := by
    have : M * ∫ x, p1_cutoff (N : ℝ) x ∂μk ≤ M * δ := mul_le_mul_of_nonneg_left hk2.le hM0
    refine this.trans ?_
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ))|
      ≤ |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂μk|
        + |∫ x, F (hlim x) ∂μk - ∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ))| :=
        abs_sub_le _ _ _
    _ < ε := by linarith


theorem p1_lemma1 {n : ℕ} {Ω : ℕ+ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ k, Ω k → (Fin n → ℝ)} {X' : Ω' → (Fin n → ℝ)}
    (hX : TendstoInDistribution X atTop X' P P')
    {h : ℕ+ → (Fin n → ℝ) → ℝ} (hmeas : ∀ k, Measurable (h k))
    {hlim : (Fin n → ℝ) → ℝ} (hcont : Continuous hlim)
    (hunif : ∀ K : Set (Fin n → ℝ), IsCompact K → TendstoUniformlyOn h hlim atTop K) :
    TendstoInDistribution (fun k => h k ∘ X k) atTop (hlim ∘ X') P P' := by
  refine ⟨fun k => (hmeas k).comp_aemeasurable (hX.forall_aemeasurable k),
    hcont.measurable.comp_aemeasurable hX.aemeasurable_limit, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  have key := p1_core _ _ hX.tendsto hmeas hcont hunif F M hM L hL
  simp only [ProbabilityMeasure.coe_mk] at key ⊢
  convert key using 2 with k
  · rw [integral_map ((hmeas k).comp_aemeasurable (hX.forall_aemeasurable k))
        hFc.aestronglyMeasurable,
      integral_map (hX.forall_aemeasurable k)
        (hFc.comp_aestronglyMeasurable (hmeas k).aestronglyMeasurable)]
    rfl
  · rw [integral_map (hcont.measurable.comp_aemeasurable hX.aemeasurable_limit)
        hFc.aestronglyMeasurable,
      integral_map (f := fun x => F (hlim x)) hX.aemeasurable_limit (hFc.comp hcont).aestronglyMeasurable]
    rfl

theorem p1_le_arrivalTime {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ d τ j) : i ≤ d (arrivalTime d j i) j := by
  obtain ⟨h0, -, hrc, -, -⟩ := hd
  have hne : ({t : ℝ | i ≤ d t j}).Nonempty := ⟨τ, hi⟩
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hconst⟩ := hrc (arrivalTime d j i)
  obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf {t : ℝ | i ≤ d t j}) hε)
  have hle : arrivalTime d j i ≤ t := csInf_le hbdd ht
  have := hconst t ⟨hle, htlt⟩
  simp only [Set.mem_ofPred_eq] at ht
  rw [this] at ht
  exact ht

theorem p1_arrival_le {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (j : Fin n) (i : ℕ) (hi1 : 1 ≤ i) : d (arrivalTime d j i) j ≤ i := by
  obtain ⟨h0, hmono, -, -, hsimple⟩ := hd
  set T := arrivalTime d j i with hT
  have hbdd : BddBelow {t : ℝ | i ≤ d t j} := by
    refine ⟨0, fun t ht => ?_⟩
    by_contra hlt
    have := h0 t (le_of_lt (not_le.mp hlt))
    simp only [Set.mem_ofPred_eq, this, Pi.zero_apply] at ht
    omega
  obtain ⟨ε, hε, hsum⟩ := hsimple T
  set s := T - ε / 2
  have hs : s ∈ Set.Ioo (T - ε) T := ⟨by simp only [s]; linarith, by simp only [s]; linarith⟩
  have hsj : d s j < i := by
    by_contra hge
    have : T ≤ s := csInf_le hbdd (not_lt.mp hge)
    linarith [hs.2]
  have hst : s ≤ T := hs.2.le
  have hle : ∀ l, d s l ≤ d T l := fun l => hmono hst l
  have h1 := hsum s hs
  have hsplit : ∀ e : Fin n → ℕ, ∑ l, e l = e j + ∑ l ∈ Finset.univ.erase j, e l := fun e =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have h2 : ∑ l ∈ Finset.univ.erase j, d s l ≤ ∑ l ∈ Finset.univ.erase j, d T l :=
    Finset.sum_le_sum fun l _ => hle l
  rw [hsplit (d T), hsplit (d s)] at h1
  omega

theorem p1_accepted_eq {n : ℕ} {τ : ℝ} {d : ℝ → Fin n → ℕ} (hd : IsArrivalPath τ d)
    (y : Fin n → ℝ) (j : Fin n) : accepted τ (lpPolicy y) d j = min (d τ j) ⌊y j⌋₊ := by
  have hset : (Finset.Icc 1 (d τ j)).filter
      (fun i => lpPolicy y (arrivalTime d j i) (fun s => d s.1) j = true) =
      Finset.Icc 1 (min (d τ j) ⌊y j⌋₊) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, lpPolicy, decide_eq_true_eq, le_min_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have h4 := p1_le_arrivalTime hd j i h1 h2
      have h5 : (i : ℝ) ≤ y j := le_trans (by exact_mod_cast h4) h3
      exact ⟨h1, h2, (Nat.le_floor_iff' (by omega)).mpr h5⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      have h4 := p1_arrival_le hd j i h1
      have h5 : (i : ℝ) ≤ y j := (Nat.le_floor_iff' (by omega)).mp h3
      exact le_trans (by exact_mod_cast h4) h5
  unfold accepted
  rw [hset, Nat.card_Icc, Nat.add_sub_cancel]

/-- The functions `h_k(y) = ∑_j f_j (y_j ∧ k⁻¹⌊k x_j⌋)`. -/
noncomputable def p1_h {n : ℕ} (f xstar : Fin n → ℝ) (k : ℕ+) (y : Fin n → ℝ) : ℝ :=
  ∑ j, f j * min (y j) (((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * xstar j⌋₊ : ℝ))

theorem p1_floor_bounds (k : ℕ+) (x : ℝ) (hx : 0 ≤ x) :
    ((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * x⌋₊ : ℝ) ≤ x ∧
      x - ((k : ℕ) : ℝ)⁻¹ < ((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * x⌋₊ : ℝ) := by
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have h1 := Nat.floor_le (mul_nonneg hk.le hx)
  have h2 := Nat.lt_floor_add_one (((k : ℕ) : ℝ) * x)
  constructor
  · rw [inv_mul_le_iff₀ hk]; exact h1
  · rw [lt_inv_mul_iff₀ hk, mul_sub, mul_inv_cancel₀ hk.ne']; linarith

theorem p1_unif {n : ℕ} (f xstar : Fin n → ℝ) (hx : ∀ j, 0 ≤ xstar j) (K : Set (Fin n → ℝ)) :
    TendstoUniformlyOn (p1_h f xstar) (fun y => ∑ j, f j * min (y j) (xstar j)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set S : ℝ := ∑ j, |f j| with hS
  obtain ⟨M, hM⟩ := exists_nat_gt (S / ε)
  rw [eventually_atTop]
  refine ⟨⟨M + 1, Nat.succ_pos M⟩, fun k hkM y _ => ?_⟩
  have hk : (0 : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hkM' : (M : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by
    have : M + 1 ≤ (k : ℕ) := hkM
    exact_mod_cast this
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hterm : ∀ j, |f j * min (y j) (xstar j) -
      f j * min (y j) (((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * xstar j⌋₊ : ℝ))| ≤
      |f j| * ((k : ℕ) : ℝ)⁻¹ := by
    intro j
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    obtain ⟨b1, b2⟩ := p1_floor_bounds k (xstar j) (hx j)
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_le]
    constructor <;> linarith
  rw [Real.dist_eq]
  unfold p1_h
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (f j * min (y j) (xstar j) -
        f j * min (y j) (((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * xstar j⌋₊ : ℝ)))|
      ≤ ∑ j, |f j| * ((k : ℕ) : ℝ)⁻¹ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm j)
    _ = S / ((k : ℕ) : ℝ) := by rw [← Finset.sum_mul, ← hS, div_eq_mul_inv]
    _ < ε := by
        rw [div_lt_iff₀ hk]
        rw [div_lt_iff₀ hε] at hM
        nlinarith

theorem p1_eq {n : ℕ} (f xstar : Fin n → ℝ) (τ : ℝ) (d : ℝ → Fin n → ℕ) (hd : IsArrivalPath τ d)
    (k : ℕ+) :
    ((k : ℕ) : ℝ)⁻¹ * revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) d =
      p1_h f xstar k (fun j => ((k : ℕ) : ℝ)⁻¹ * (d τ j : ℝ)) := by
  have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ)⁻¹ := by positivity
  unfold revenue p1_h
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [p1_accepted_eq hd, Pi.smul_apply, smul_eq_mul, Nat.cast_min, mul_left_comm,
    mul_min_of_nonneg _ _ hk]

theorem p1_bound {n : ℕ} (f xstar : Fin n → ℝ) (hx : ∀ j, 0 ≤ xstar j) (k : ℕ+)
    (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) :
    |p1_h f xstar k y| ≤ ∑ j, |f j| * xstar j := by
  unfold p1_h
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  obtain ⟨b1, -⟩ := p1_floor_bounds k (xstar j) (hx j)
  have h0 : 0 ≤ min (y j) (((k : ℕ) : ℝ)⁻¹ * (⌊((k : ℕ) : ℝ) * xstar j⌋₊ : ℝ)) :=
    le_min (hy j) (by positivity)
  rw [abs_of_nonneg h0]
  exact (min_le_right _ _).trans b1

end LPAllocRM

open LPAllocRM in
theorem solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin m → ℝ) (f : Fin n → ℝ) (τ : ℝ)
    (μ : Fin n → ℝ) (xstar : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (hA : ∀ i j, 0 ≤ A i j) (hτ : 0 < τ)
    (hx : IsLPOptimal A c μ f xstar)
    {Ω : ℕ+ → Type*} [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k))
    [∀ k, IsProbabilityMeasure (P k)] (D : ∀ k, Ω k → ℝ → Fin n → ℕ)
    (hD : IsScaledFamily τ μ P D)
    (h7 : TendstoInDistribution (fun (k : ℕ+) (ω : Ω k) (j : Fin n) => ((k : ℕ) : ℝ)⁻¹ * (D k ω τ j : ℝ))
      atTop (fun _ : Unit => μ) P (Measure.dirac ())) :
    TendstoInDistribution
        (fun (k : ℕ+) (ω : Ω k) =>
          ((k : ℕ) : ℝ)⁻¹ * revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω))
        atTop (fun _ : Unit => f ⬝ᵥ xstar) P (Measure.dirac ()) ∧
      Tendsto
        (fun k : ℕ+ =>
          ((k : ℕ) : ℝ)⁻¹ * ∫ ω, revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω) ∂(P k))
        atTop (𝓝 (f ⬝ᵥ xstar)) := by
  have hx0 : ∀ j, 0 ≤ xstar j := fun j => hx.1.2.1 j
  have hxμ : ∀ j, xstar j ≤ μ j := fun j => hx.1.2.2 j
  have hcont : Continuous (fun y : Fin n → ℝ => ∑ j, f j * min (y j) (xstar j)) := by fun_prop
  have hmeas : ∀ k, Measurable (p1_h f xstar k) := fun k => by
    unfold p1_h; fun_prop
  have hY := p1_lemma1 h7 hmeas hcont (fun K _ => p1_unif f xstar hx0 K)
  have hi : TendstoInDistribution
      (fun (k : ℕ+) (ω : Ω k) =>
        ((k : ℕ) : ℝ)⁻¹ * revenue f τ (lpPolicy (((k : ℕ) : ℝ) • xstar)) (D k ω))
      atTop (fun _ : Unit => f ⬝ᵥ xstar) P (Measure.dirac ()) := by
    refine hY.congr (fun k => ?_) (ae_of_all _ fun _ => ?_)
    · filter_upwards [hD.path k] with ω hω
      exact (p1_eq f xstar τ (D k ω) hω k).symm
    · simp only [Function.comp_apply, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by rw [min_eq_right (hxμ j)]
  refine ⟨hi, ?_⟩
  set B : ℝ := ∑ j, |f j| * xstar j + |f ⬝ᵥ xstar| with hB
  have hB0 : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hx0 j))
    (abs_nonneg _)
  let G : BoundedContinuousFunction ℝ ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun y => max (-B) (min B y), by fun_prop⟩ (2 * B)
      (fun a b => by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        rw [abs_le]
        constructor <;>
        linarith [le_max_left (-B) (min B a), le_max_left (-B) (min B b),
          max_le (neg_le_self hB0) (min_le_left B a), max_le (neg_le_self hB0) (min_le_left B b)])
  have hGapp : ∀ y, G y = max (-B) (min B y) := fun _ => rfl
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hi.tendsto) G
  simp only [ProbabilityMeasure.coe_mk] at hG
  have hS0 : 0 ≤ ∑ j, |f j| * xstar j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg (f j)) (hx0 j)
  have hβ1 := le_abs_self (f ⬝ᵥ xstar)
  have hβ2 := neg_abs_le (f ⬝ᵥ xstar)
  rw [integral_map (aemeasurable_const) G.continuous.aestronglyMeasurable, integral_dirac,
    hGapp, min_eq_right (by rw [hB]; linarith), max_eq_right (by rw [hB]; linarith)] at hG
  refine hG.congr fun k => ?_
  rw [integral_map (hi.forall_aemeasurable k) G.continuous.aestronglyMeasurable,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hD.path k] with ω hω
  have hb := p1_bound f xstar hx0 k (fun j => ((k : ℕ) : ℝ)⁻¹ * (D k ω τ j : ℝ))
    (fun j => by positivity)
  rw [← p1_eq f xstar τ (D k ω) hω k] at hb
  rw [abs_le] at hb
  have h1 : 0 ≤ |f ⬝ᵥ xstar| := abs_nonneg _
  show max (-B) (min B _) = _
  rw [min_eq_right (by rw [hB]; linarith), max_eq_right (by rw [hB]; linarith)]
