-- Prove2me | solution 1 for SortingCounterexamples.Optimal.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:54:31.446258+00:00
-- url     : https://prove2.me/submissions/26f75d8b-17aa-4253-80af-55f6ae4dda82

import Mathlib
import Definitions.hex_56.hex_18.Def_LogConcaveOn
import Theorems.hex_48.hex_ca.Thm_SortingCounterexamples_Optimal_UB_grunbaum

open MeasureTheory

namespace F9aux

theorem ball_sub {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (x0 y : Fin n → ℝ) (δ : ℝ)
    (hball : Metric.ball x0 δ ⊆ C) (hy : y ∈ C) (l : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1 / 2) :
    Metric.ball ((1 - l) • x0 + l • y) (δ / 2) ⊆ C := by
  intro z hz
  have h1l : 0 < 1 - l := by linarith
  set w : Fin n → ℝ := (1 - l)⁻¹ • (z - l • y) with hw
  have hzw : z = (1 - l) • w + l • y := by
    rw [hw, smul_smul, mul_inv_cancel₀ h1l.ne', one_smul]; abel
  have hwmem : w ∈ C := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have e : z - ((1 - l) • x0 + l • y) = (1 - l) • (w - x0) := by rw [hzw]; module
    rw [Metric.mem_ball, dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_pos h1l] at hz
    have hn := norm_nonneg (w - x0)
    nlinarith
  rw [hzw]
  exact hC hwmem hy h1l.le hl0 (by ring)

theorem convex_bounded {n : ℕ} (C : Set (Fin n → ℝ)) (hC : Convex ℝ C) (x0 : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hball : Metric.ball x0 δ ⊆ C) (V : ℝ) (hV : volume C ≤ ENNReal.ofReal V) :
    ∀ y ∈ C, dist y x0 < 2 * δ * (V / δ ^ n) + 1 := by
  intro y hy
  set r := dist y x0 with hr
  have hr0 : 0 ≤ r := dist_nonneg
  have hδn : 0 < δ ^ n := pow_pos hδ n

  set J : ℕ := ⌊r / (2 * δ)⌋₊ + 1 with hJ
  rcases eq_or_lt_of_le hr0 with h0 | hrpos
  · rw [← h0]
    have hV0 : 0 ≤ V := by
      by_contra hneg
      push Not at hneg
      have : volume (Metric.ball x0 δ) ≤ ENNReal.ofReal V := (measure_mono hball).trans hV
      rw [ENNReal.ofReal_of_nonpos hneg.le, Real.volume_pi_ball x0 hδ] at this
      simp at this
      linarith [pow_pos (by linarith : (0:ℝ) < 2 * δ) n]
    positivity
  set c : ℕ → (Fin n → ℝ) := fun j => (1 - (j * δ / r)) • x0 + (j * δ / r) • y with hc
  have hsub : ∀ j ∈ Finset.range J, Metric.ball (c j) (δ / 2) ⊆ C := by
    intro j hj
    rw [Finset.mem_range] at hj
    apply ball_sub C hC x0 y δ hball hy
    · positivity
    · have hjle : (j : ℝ) ≤ r / (2 * δ) := by
        have : j ≤ ⌊r / (2 * δ)⌋₊ := by omega
        exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
      rw [div_le_iff₀ hrpos]
      rw [le_div_iff₀ (by positivity)] at hjle
      linarith
  have hdist : ∀ j k : ℕ, dist (c j) (c k) = |(j : ℝ) - k| * δ := by
    intro j k
    rw [dist_eq_norm]
    have : c j - c k = (((j : ℝ) - k) * δ / r) • (y - x0) := by
      simp only [hc]
      module
    rw [this, norm_smul, ← dist_eq_norm, ← hr, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hδ, abs_of_pos hrpos]
    field_simp
  have hdisj : (↑(Finset.range J) : Set ℕ).PairwiseDisjoint (fun j => Metric.ball (c j) (δ / 2)) := by
    intro j _ k _ hjk
    apply Metric.ball_disjoint_ball
    rw [hdist]
    have : (1 : ℝ) ≤ |(j : ℝ) - k| := by
      rcases lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  have hvol : volume (⋃ j ∈ Finset.range J, Metric.ball (c j) (δ / 2)) =
      ∑ j ∈ Finset.range J, volume (Metric.ball (c j) (δ / 2)) :=
    measure_biUnion_finset hdisj (fun j _ => Metric.isOpen_ball.measurableSet)
  have hle : ∑ j ∈ Finset.range J, volume (Metric.ball (c j) (δ / 2)) ≤ ENNReal.ofReal V := by
    rw [← hvol]
    exact (measure_mono (Set.iUnion₂_subset hsub)).trans hV
  simp only [Real.volume_pi_ball _ (by positivity : (0:ℝ) < δ / 2), Finset.sum_const,
    Finset.card_range, Fintype.card_fin, nsmul_eq_mul] at hle
  have h2 : 2 * (δ / 2) = δ := by ring
  rw [h2, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at hle
  have hV0 : 0 ≤ V := by
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos hneg.le] at hle
    simp at hle
    have : (0:ℝ) < J * δ ^ n := by positivity
    linarith
  rw [ENNReal.ofReal_le_ofReal_iff hV0] at hle
  have hJr : r / (2 * δ) < J := by
    rw [hJ]; push_cast; exact Nat.lt_floor_add_one _
  have : (J : ℝ) ≤ V / δ ^ n := by rw [le_div_iff₀ hδn]; exact hle
  have := lt_of_lt_of_le hJr this
  rw [div_lt_iff₀ (by positivity)] at this
  linarith


theorem decay {n : ℕ} (q : (Fin n → ℝ) → ℝ) (hq : ConvexOptimization.LogConcaveOn Set.univ q)
    (hint : Integrable q) (x0 : Fin n → ℝ) (δ t0 : ℝ) (hδ : 0 < δ) (ht0 : 0 < t0)
    (hball : ∀ x ∈ Metric.ball x0 δ, t0 ≤ q x) :
    ∃ R : ℝ, 0 < R ∧ ∀ y, R ≤ dist y x0 → q y ≤ t0 * Real.exp (-(dist y x0 / R)) := by
  set c := t0 * Real.exp (-1) with hcdef
  have hc : 0 < c := by positivity
  have hct : c ≤ t0 := by
    rw [hcdef]; nlinarith [Real.exp_le_one_iff.2 (by norm_num : (-1:ℝ) ≤ 0), Real.exp_pos (-1)]
  set C : Set (Fin n → ℝ) := {x | c ≤ q x} with hC
  have hconv : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    simp only [hC, Set.mem_ofPred_eq] at hx hy ⊢
    calc c = c ^ a * c ^ b := by rw [← Real.rpow_add hc, hab, Real.rpow_one]
      _ ≤ q x ^ a * q y ^ b := by
          apply mul_le_mul (Real.rpow_le_rpow hc.le hx ha) (Real.rpow_le_rpow hc.le hy hb)
            (by positivity) (Real.rpow_nonneg (hc.le.trans hx) _)
      _ ≤ q (a • x + b • y) := hq.2 x trivial y trivial a b ha hb hab
  have hballC : Metric.ball x0 δ ⊆ C := fun x hx => hct.trans (hball x hx)
  have hq0 : ∀ x, 0 ≤ q x := fun x => hq.1 x trivial

  have hvol : volume C ≤ ENNReal.ofReal ((∫ x, q x) / c) := by
    have hm := mul_meas_ge_le_lintegral₀ (μ := volume)
      (f := fun x => ENNReal.ofReal (q x)) hint.aemeasurable.ennreal_ofReal (ENNReal.ofReal c)
    have hset : {x | ENNReal.ofReal c ≤ ENNReal.ofReal (q x)} = C := by
      ext x; simp only [Set.mem_ofPred_eq, hC]; exact ENNReal.ofReal_le_ofReal_iff (hq0 x)
    rw [hset, ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hq0)] at hm
    rw [ENNReal.ofReal_div_of_pos hc]
    rw [ENNReal.le_div_iff_mul_le (by simp [hc]) (by simp)]
    rw [mul_comm]; exact hm
  set R := 2 * δ * (((∫ x, q x) / c) / δ ^ n) + 1 with hR
  have hbound := convex_bounded C hconv x0 δ hδ hballC _ hvol
  have hR0 : 0 < R := by
    have : 0 ≤ (∫ x, q x) / c := div_nonneg (integral_nonneg hq0) hc.le
    rw [hR]; positivity
  refine ⟨R, hR0, fun y hy => ?_⟩
  set r := dist y x0 with hr
  have hr0 : 0 < r := lt_of_lt_of_le hR0 hy
  set l := R / r with hl
  have hl0 : 0 < l := div_pos hR0 hr0
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hr0]; exact hy
  set z := (1 - l) • x0 + l • y with hz
  have hzd : dist z x0 = R := by
    rw [dist_eq_norm]
    have : z - x0 = l • (y - x0) := by rw [hz]; module
    rw [this, norm_smul, ← dist_eq_norm, ← hr, Real.norm_eq_abs, abs_of_pos hl0, hl]
    field_simp
  have hzC : z ∉ C := fun hzC => by
    have := hbound z hzC; rw [hzd] at this; linarith
  have hzc : q z < c := by
    simp only [hC, Set.mem_ofPred_eq, not_le] at hzC; exact hzC
  have hlc := hq.2 x0 trivial y trivial (1 - l) l (by linarith) hl0.le (by ring)
  rw [← hz] at hlc
  have hx0 : t0 ≤ q x0 := hball x0 (Metric.mem_ball_self hδ)
  rcases eq_or_lt_of_le (hq0 y) with hy0 | hypos
  · rw [← hy0]; positivity

  have hx0pos : 0 < q x0 := lt_of_lt_of_le ht0 hx0
  have hlhs_pos : 0 < q x0 ^ (1 - l) * q y ^ l := by positivity
  have hlog := Real.log_lt_log hlhs_pos (lt_of_le_of_lt hlc hzc)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx0pos, Real.log_rpow hypos,
    hcdef, Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hlx0 : Real.log t0 ≤ Real.log (q x0) := Real.log_le_log ht0 hx0
  have h1 : l * Real.log (q y) < l * Real.log t0 - 1 := by nlinarith
  have h2 : Real.log (q y) < Real.log t0 - 1 / l := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt']
    rw [div_lt_iff₀ hl0]; nlinarith
  have h3 : 1 / l = r / R := by rw [hl]; field_simp
  rw [h3] at h2
  have := Real.exp_lt_exp.2 h2
  rw [Real.exp_log hypos, Real.exp_sub, Real.exp_log ht0] at this
  rw [show -(r / R) = -(r / R) from rfl, Real.exp_neg, ← div_eq_mul_inv]
  exact this.le


theorem kernel_integrable {n : ℕ} (hn : 1 ≤ n) (A R : ℝ) (hR : 0 < R) :
    Integrable (fun v : Fin n → ℝ => (‖v‖ + A) * Real.exp (-(‖v‖ / R))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key := integrable_fun_norm_addHaar (E := Fin n → ℝ) (volume : Measure (Fin n → ℝ))
    (f := fun s : ℝ => (s + A) * Real.exp (-(s / R)))
  refine key.2 ?_
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
  have h1 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n:ℝ)) (p := 1) (b := R⁻¹)
    (by have : (0:ℝ) ≤ n := by positivity
        linarith) one_pos (inv_pos.2 hR)
  have h2 := integrableOn_rpow_mul_exp_neg_mul_rpow (s := ((n - 1 : ℕ) : ℝ)) (p := 1) (b := R⁻¹)
    (by have : (0:ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by positivity
        linarith) one_pos (inv_pos.2 hR)
  refine (h1.add (h2.const_mul A)).congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp only [Pi.add_apply, smul_eq_mul, Real.rpow_one, Real.rpow_natCast]
  rw [hfin]
  have e1 : x ^ n = x ^ (n - 1) * x := by
    rw [← pow_succ]; congr 1; omega
  have e2 : -R⁻¹ * x = -(x / R) := by ring
  rw [e1, e2]; ring

theorem moment_integrable {n : ℕ} (q : (Fin n → ℝ) → ℝ) (hmeas : Measurable q)
    (hq0 : ∀ x, 0 ≤ q x) (hint : Integrable q) (x0 : Fin n → ℝ) (R t0 : ℝ) (hR : 0 < R)
    (ht0 : 0 ≤ t0)
    (hdec : ∀ y, R ≤ dist y x0 → q y ≤ t0 * Real.exp (-(dist y x0 / R))) :
    Integrable (fun x => q x • x) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : (fun x : Fin 0 → ℝ => q x • x) = fun _ => 0 := by
      funext x; rw [Subsingleton.elim x 0, smul_zero]
    rw [this]; exact integrable_zero _ _ _
  have hk := (kernel_integrable hn ‖x0‖ R hR).comp_sub_right x0
  refine Integrable.mono' ((hint.const_mul (‖x0‖ + R)).add (hk.const_mul t0))
    (hmeas.smul measurable_id).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hq0 x)]
  have hxn : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
    have := norm_add_le (x - x0) x0; simpa using this
  have hk0 : 0 ≤ t0 * ((‖x - x0‖ + ‖x0‖) * Real.exp (-(‖x - x0‖ / R))) := by positivity
  have hq1 : 0 ≤ (‖x0‖ + R) * q x := mul_nonneg (by positivity) (hq0 x)
  show q x * ‖x‖ ≤ (‖x0‖ + R) * q x + t0 * ((‖x - x0‖ + ‖x0‖) * Real.exp (-(‖x - x0‖ / R)))
  rcases lt_or_ge (dist x x0) R with h | h
  · rw [dist_eq_norm] at h
    have : q x * ‖x‖ ≤ (‖x0‖ + R) * q x := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (hq0 x)
    linarith
  · have hd := hdec x h
    rw [dist_eq_norm] at hd
    have : q x * ‖x‖ ≤ t0 * ((‖x - x0‖ + ‖x0‖) * Real.exp (-(‖x - x0‖ / R))) := by
      calc q x * ‖x‖ ≤ (t0 * Real.exp (-(‖x - x0‖ / R))) * (‖x - x0‖ + ‖x0‖) :=
            mul_le_mul hd hxn (norm_nonneg _) (by positivity)
        _ = _ := by ring
    linarith

end F9aux

theorem solution {n : ℕ} (p : (Fin n → ℝ) → ℝ)
    (hp : ConvexOptimization.LogConcaveOn Set.univ p) (hmass : ∫ x, p x = 1)
    (a : Fin n → ℝ) (ha : a ≠ 0) (b : ℝ)
    (hc : b ≤ ∑ i, a i * (∫ x, p x • x) i) :
    Real.exp (-1) ≤ ∫ x in {x : Fin n → ℝ | b ≤ ∑ i, a i * x i}, p x := by
  classical
  have hpint : Integrable p := by
    by_contra h; rw [integral_undef h] at hmass; norm_num at hmass
  have hp0 : ∀ x, 0 ≤ p x := fun x => hp.1 x trivial
  set K : Set (Fin n → ℝ) := {x | 0 < p x} with hK
  have hKc : Convex ℝ K := by
    intro x hx y hy a' b' ha' hb' hab
    simp only [hK, Set.mem_ofPred_eq] at hx hy ⊢
    exact lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _))
      (hp.2 x trivial y trivial a' b' ha' hb' hab)
  set U := interior K with hU
  have hUo : IsOpen U := isOpen_interior
  have hUc : Convex ℝ U := hKc.interior
  have hUK : U ⊆ K := interior_subset
  have hlogc : ConcaveOn ℝ U (fun x => Real.log (p x)) := by
    refine ⟨hUc, fun x hx y hy a' b' ha' hb' hab => ?_⟩
    have hx' : 0 < p x := hUK hx
    have hy' : 0 < p y := hUK hy
    have h := hp.2 x trivial y trivial a' b' ha' hb' hab
    have hpos : 0 < p x ^ a' * p y ^ b' := by positivity
    have := Real.log_le_log hpos h
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx', Real.log_rpow hy'] at this
    simpa [smul_eq_mul] using this
  have hcont : ContinuousOn p U :=
    ((hlogc.continuousOn hUo).rexp).congr (fun x hx => (Real.exp_log (hUK hx)).symm)
  set q : (Fin n → ℝ) → ℝ := U.indicator p with hq
  have hqm : Measurable q := by
    have h := ContinuousOn.measurable_piecewise (f := p) (g := fun _ => (0:ℝ)) (s := U) hcont
      continuousOn_const hUo.measurableSet
    convert h using 1
    funext x; simp [hq, Set.indicator, Set.piecewise]
  have hq0 : ∀ x, 0 ≤ q x := fun x => Set.indicator_nonneg (fun y _ => hp0 y) x
  have hqlc : ConvexOptimization.LogConcaveOn Set.univ q := by
    refine ⟨fun x _ => hq0 x, fun x _ y _ a' b' ha' hb' hab => ?_⟩
    by_cases hx : x ∈ U
    · by_cases hy : y ∈ U
      · have hz : a' • x + b' • y ∈ U := hUc hx hy ha' hb' hab
        rw [hq, Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz]
        exact hp.2 x trivial y trivial a' b' ha' hb' hab
      · rcases eq_or_lt_of_le hb' with hb0 | hbpos
        · have h1 : a' = 1 := by linarith
          subst h1; rw [← hb0]; simp
        · rw [show q y = 0 from Set.indicator_of_notMem hy _, Real.zero_rpow hbpos.ne', mul_zero]
          exact hq0 _
    · rcases eq_or_lt_of_le ha' with ha0 | hapos
      · have h1 : b' = 1 := by linarith
        subst h1; rw [← ha0]; simp
      · rw [show q x = 0 from Set.indicator_of_notMem hx _, Real.zero_rpow hapos.ne', zero_mul]
        exact hq0 _
  have hae : q =ᵐ[volume] p := by
    have hnull : volume (frontier K) = 0 := hKc.addHaar_frontier volume
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) hnull)
    simp only [Set.mem_ofPred_eq] at hx
    by_cases hxU : x ∈ U
    · exact absurd (Set.indicator_of_mem hxU p) hx
    · have hpx : p x ≠ 0 := by
        intro h0; apply hx; rw [hq, Set.indicator_of_notMem hxU, h0]
      have hxK : x ∈ K := lt_of_le_of_ne (hp0 x) (Ne.symm hpx)
      exact ⟨subset_closure hxK, hxU⟩
  have hqint : Integrable q := hpint.congr hae.symm
  have hqmass : ∫ x, q x = 1 := by rw [integral_congr_ae hae]; exact hmass
  have hbar : ∫ x, q x • x = ∫ x, p x • x :=
    integral_congr_ae (hae.mono fun x hx => by simp only; rw [hx])
  have hUne : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h0 : q = 0 := by funext x; simp [hq, hne]
    rw [h0] at hqmass; simp at hqmass
  obtain ⟨x0, hx0⟩ := hUne
  have hpx0 : 0 < p x0 := hUK hx0
  have hev : ∀ᶠ x in nhds x0, p x0 / 2 < p x ∧ x ∈ U :=
    ((hcont.continuousAt (hUo.mem_nhds hx0)).eventually
      (lt_mem_nhds (by linarith : p x0 / 2 < p x0))).and (hUo.mem_nhds hx0)
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hball : ∀ x ∈ Metric.ball x0 δ, p x0 / 2 ≤ q x := fun x hx => by
    obtain ⟨h1, h2⟩ := hδb x hx
    rw [hq, Set.indicator_of_mem h2]; exact h1.le
  obtain ⟨R, hR, hdec⟩ := F9aux.decay q hqlc hqint x0 δ (p x0 / 2) hδ (by positivity) hball
  have hmom := F9aux.moment_integrable q hqm hq0 hqint x0 R (p x0 / 2) hR (by positivity) hdec
  have key := SortingCounterexamples.Optimal.UB.grunbaum q hqm hqlc hqmass hmom a b
    (by rw [hbar]; exact hc)
  rw [integral_congr_ae (ae_restrict_of_ae hae)] at key
  exact key
