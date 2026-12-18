-- Prove2me | solution 1 for MultiunitProphetEVT.weibull_dp_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:03:47.617386+00:00
-- url     : https://prove2.me/submissions/9d1e0246-4298-45f9-9eba-893c4bf69794

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_08.hex_b3.Thm_MultiunitProphetEVT_weibull_endpoint_regVar
import Theorems.hex_84.hex_2b.Thm_MultiunitProphetEVT_weibull_tail_regVar
import Theorems.hex_99.hex_bf.Thm_MultiunitProphetEVT_weibull_tail_integral
import Theorems.hex_be.hex_ca.Thm_MultiunitProphetEVT_rightEndpoint_of_neg

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set

private lemma quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (v : ℝ) : ResAllocGaps.quantile μ p ≤ v ↔ p ≤ cdf μ v := by
  set S := {w : ℝ | p ≤ cdf μ w} with hS
  have hbdd : BddBelow S := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0)).exists
    refine ⟨w, fun s hs => ?_⟩
    by_contra h
    push Not at h
    have := (cdf μ).mono h.le
    simp only [hS, mem_ofPred_eq] at hs
    linarith
  have hne : S.Nonempty := by
    obtain ⟨w, hw⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨w, hw.le⟩
  have hq : ResAllocGaps.quantile μ p = sInf S := rfl
  constructor
  · intro hqv
    have hup : ∀ w, v < w → p ≤ cdf μ w := by
      intro w hw
      obtain ⟨s, hs, hsw⟩ := exists_lt_of_csInf_lt hne (lt_of_le_of_lt (hq ▸ hqv) hw)
      exact le_trans hs ((cdf μ).mono hsw.le)
    have hrc : Tendsto (cdf μ) (nhdsWithin v (Ioi v)) (nhds (cdf μ v)) :=
      ((cdf μ).right_continuous v).mono Ioi_subset_Ici_self
    exact ge_of_tendsto hrc (eventually_nhdsWithin_of_forall fun w hw => hup w hw)
  · intro h
    rw [hq]
    exact csInf_le hbdd h

private lemma quantile_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {p q : ℝ} (hp0 : 0 < p)
    (hq1 : q < 1) (hpq : p ≤ q) : ResAllocGaps.quantile μ p ≤ ResAllocGaps.quantile μ q := by
  rw [quantile_le_iff μ hp0 (lt_of_le_of_lt hpq hq1)]
  exact le_trans hpq ((quantile_le_iff μ (lt_of_lt_of_le hp0 hpq) hq1 _).mp le_rfl)

private lemma U_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t : ℝ} (hs : 1 < s) (hst : s ≤ t) :
    U μ s ≤ U μ t := by
  unfold U
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  apply quantile_mono μ
  · rw [sub_pos, div_lt_one hs0]; exact hs
  · have : 0 < 1 / t := by positivity
    linarith
  · have : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs0 hst
    linarith

section Rfacts
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private lemma tailF_anti {x y : ℝ} (hxy : x ≤ y) : tailF μ y ≤ tailF μ x := by
  unfold tailF; linarith [(cdf μ).mono hxy]

private lemma tailF_nonneg (x : ℝ) : 0 ≤ tailF μ x := by
  unfold tailF; linarith [cdf_le_one μ x]

private lemma tailF_le_one (x : ℝ) : tailF μ x ≤ 1 := by
  unfold tailF; linarith [cdf_nonneg μ x]

private lemma tailF_meas : Measurable (tailF μ) := by
  have : Measurable (fun x => cdf μ x) := (cdf μ).mono.measurable
  unfold tailF; exact measurable_const.sub this

/-- `R x - R y = ∫_{(x,y]} F̄` and the two-sided bound. -/
private lemma R_diff (hint : ∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) {x y : ℝ} (hxy : x ≤ y) :
    tailF μ y * (y - x) ≤ (∫ u in Ioi x, tailF μ u) - ∫ u in Ioi y, tailF μ u ∧
      (∫ u in Ioi x, tailF μ u) - (∫ u in Ioi y, tailF μ u) ≤ tailF μ x * (y - x) := by
  have hsplit : (∫ u in Ioi x, tailF μ u) =
      (∫ u in Ioc x y, tailF μ u) + ∫ u in Ioi y, tailF μ u := by
    rw [← Ioc_union_Ioi_eq_Ioi hxy]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      ((hint x).mono_set Ioc_subset_Ioi_self) (hint y)
  have hintIoc : IntegrableOn (tailF μ) (Ioc x y) := (hint x).mono_set Ioc_subset_Ioi_self
  have hvol : volume.real (Ioc x y) = y - x := by
    rw [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
  rw [hsplit, add_sub_cancel_right]
  constructor
  · have := setIntegral_ge_of_const_le (c := tailF μ y) (f := tailF μ) measurableSet_Ioc
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (fun u hu => tailF_anti μ hu.2) hintIoc
    rw [hvol, smul_eq_mul] at this; linarith
  · have h := setIntegral_mono_on hintIoc (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun u hu => tailF_anti μ hu.1.le (y := u) (x := x))
    rw [setIntegral_const, hvol, smul_eq_mul] at h
    linarith

end Rfacts

private lemma endpoint_unique (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ}
    (hx : IsRightEndpoint μ x) (hy : IsRightEndpoint μ y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · have := hy.2 x h; rw [hx.1] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := hx.2 y h; rw [hy.1] at this; exact absurd this (lt_irrefl _)

/-- The S2 algebra (Weibull form). -/
private lemma w2_alg {n c0 a b Ra Rb Fa Fb : ℝ} (hn : 2 ≤ n) (hb : 0 < b) (hab : b < a)
    (hFb : 0 < Fb) (hRb : 0 < Rb) (hRa' : c0 * a = (n - 1) * Ra)
    (hRb' : c0 * b = n * Rb) (hlow : Fb * (a - b) ≤ Ra - Rb) (hup : Ra - Rb ≤ Fa * (a - b)) :
    (n * (a - b) / b) * (1 - 1 / n - Rb / (b * Fb)) ≤ Rb / (b * Fb) ∧
      Rb / (b * Fb) ≤ (n * (a - b) / b) * ((1 - 1 / n) * (Fa / Fb) - Rb / (b * Fb)) := by
  set K := Rb / (b * Fb) with hKdef
  have hK : Rb = K * (b * Fb) := by rw [hKdef]; field_simp
  have hnpos : 0 < n := by linarith
  have hc : c0 = K * Fb * n := by
    have h1 : (c0 - K * Fb * n) * b = 0 := by rw [hK] at hRb'; linear_combination hRb'
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · linarith
  have hid : (n - 1) * (Ra - Rb) = K * Fb * (n * (a - b) + b) := by
    linear_combination (-1) * hRa' + (-(n - 1)) * hK + a * hc
  have hn1 : 0 ≤ n - 1 := by linarith
  have key1 : (n - 1) * (a - b) ≤ K * (n * (a - b) + b) := by
    have e := mul_le_mul_of_nonneg_left hlow hn1
    rw [hid] at e
    have e2 : Fb * ((n - 1) * (a - b)) ≤ Fb * (K * (n * (a - b) + b)) := by linarith
    exact le_of_mul_le_mul_left e2 hFb
  have key2 : K * (n * (a - b) + b) ≤ (n - 1) * (Fa / Fb) * (a - b) := by
    have e := mul_le_mul_of_nonneg_left hup hn1
    rw [hid] at e
    have e3 : (n - 1) * (Fa * (a - b)) = Fb * ((n - 1) * (Fa / Fb) * (a - b)) := by
      field_simp
    rw [e3] at e
    have e4 : K * Fb * (n * (a - b) + b) = Fb * (K * (n * (a - b) + b)) := by ring
    rw [e4] at e
    exact le_of_mul_le_mul_left e hFb
  constructor
  · have e : n * (a - b) / b * (1 - 1 / n - K) = ((n - 1) * (a - b) - K * (n * (a - b))) / b := by
      field_simp
    rw [e, div_le_iff₀ hb]
    linarith
  · have e : n * (a - b) / b * ((1 - 1 / n) * (Fa / Fb) - K) =
        ((n - 1) * (Fa / Fb) * (a - b) - K * (n * (a - b))) / b := by
      field_simp
    rw [e, le_div_iff₀ hb]
    linarith

set_option maxHeartbeats 1000000 in
theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) (γ : ℝ)
    (hγ : γ < 0) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) (xs : ℝ)
    (hxs : IsRightEndpoint μ xs) :
    ∃ A : ℕ → ℝ, (∀ n : ℕ, 0 < A n) ∧
      Tendsto (fun n : ℕ => A n / (xs - U μ n)) atTop (nhds 1) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n)) atTop (nhds γ) ∧
      ∀ y : ℝ, 0 < y → Tendsto (fun n : ℕ => (n : ℝ) *
        (∫ u in Ioi (xs - A (n - 1) * y), tailF μ u) / A n) atTop
        (nhds (-γ / (1 - γ) * y ^ (-(1 - γ) / γ))) := by
  obtain ⟨hapos, harv⟩ := weibull_endpoint_regVar μ hμ γ hγ hD xs hxs
  obtain ⟨hgpos, hgrv⟩ := weibull_tail_regVar μ hμ γ hγ hD xs hxs
  obtain ⟨hint, hK⟩ := weibull_tail_integral μ hμ γ hγ hD xs hxs
  obtain ⟨xs', -, hxs', hUn⟩ := rightEndpoint_of_neg μ hμ γ hγ hD
  rw [endpoint_unique μ hxs' hxs] at hUn
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = -γ / (1 - γ) := ⟨_, rfl⟩
  have h1γ : 0 < 1 - γ := by linarith
  have hc0 : 0 < c0 := by rw [hc0def]; exact div_pos (by linarith) h1γ
  have hc01 : c0 < 1 := by rw [hc0def, div_lt_one h1γ]; linarith
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s => ∫ u in Ioi (xs - s), tailF μ u := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => tailF μ (xs - s) := ⟨_, rfl⟩
  have hgpos' : ∀ s, 0 < s → 0 < g s := fun s hs => by rw [hg]; exact hgpos s hs
  have hgle1 : ∀ s, g s ≤ 1 := fun s => by rw [hg]; exact tailF_le_one μ _
  have hgnn : ∀ s, 0 ≤ g s := fun s => by rw [hg]; exact tailF_nonneg μ _
  have hgmono : ∀ s s', s ≤ s' → g s ≤ g s' := fun s s' h => by
    rw [hg]; exact tailF_anti μ (by linarith)
  have hRd : ∀ s s', s ≤ s' → (s' - s) * g s ≤ R s' - R s ∧ R s' - R s ≤ (s' - s) * g s' := by
    intro s s' hss
    have h := R_diff μ hint (show xs - s' ≤ xs - s by linarith)
    rw [hR, hg]
    simp only
    rw [show xs - s - (xs - s') = s' - s by ring] at h
    constructor <;> linarith [h.1, h.2]
  have hR0 : R 0 = 0 := by
    rw [hR]; simp only [sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun u hu => by
      have h1 := (cdf μ).mono (le_of_lt (mem_Ioi.mp hu))
      rw [hxs.1] at h1
      show tailF μ u = 0
      unfold tailF; linarith [cdf_le_one μ u])]
    simp
  have hRnn : ∀ s, 0 ≤ s → 0 ≤ R s := by
    intro s hs; have := (hRd 0 s hs).1; rw [hR0] at this
    have := mul_nonneg hs (hgnn 0); linarith
  have hRle : ∀ s, 0 ≤ s → R s ≤ s * g s := by
    intro s hs; have := (hRd 0 s hs).2; rw [hR0] at this; linarith
  have hRpos : ∀ s, 0 < s → 0 < R s := by
    intro s hs
    have h1 := (hRd (s / 2) s (by linarith)).1
    have h2 := hRnn (s / 2) (by linarith)
    have h3 := hgpos' (s / 2) (by linarith)
    nlinarith
  have hψmono : ∀ s s', 0 < s → s ≤ s' → R s / s ≤ R s' / s' := by
    intro s s' hs hss
    have h1 := (hRd s s' hss).1
    have h2 := hRle s hs.le
    rw [div_le_div_iff₀ hs (by linarith)]
    have : (s' - s) * R s ≤ (s' - s) * (s * g s) := mul_le_mul_of_nonneg_left h2 (by linarith)
    nlinarith
  have hRcont : Continuous R := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    rcases le_total x y with hxy | hxy
    · have h1 := hRd x y hxy
      have : (y - x) * g y ≤ (y - x) * 1 := mul_le_mul_of_nonneg_left (hgle1 y) (by linarith)
      have : 0 ≤ (y - x) * g x := mul_nonneg (by linarith) (hgnn x)
      rw [abs_lt] at hy ⊢; constructor <;> linarith
    · have h1 := hRd y x hxy
      have : (x - y) * g x ≤ (x - y) * 1 := mul_le_mul_of_nonneg_left (hgle1 x) (by linarith)
      have : 0 ≤ (x - y) * g y := mul_nonneg (by linarith) (hgnn y)
      rw [abs_lt] at hy ⊢; constructor <;> linarith
  -- g → 0 at 0+
  have hg0 : Tendsto g (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    set t : ℝ := max 2 (2 / δ) with ht
    have ht1 : 1 < t := by linarith [le_max_left 2 (2 / δ)]
    have ht0 : 0 < t := by linarith
    have hUt := hapos t ht1
    have hcdf : 1 - 1 / t ≤ cdf μ (U μ t) := by
      have hp0 : 0 < 1 - 1 / t := by rw [sub_pos, div_lt_one ht0]; exact ht1
      have hp1 : 1 - 1 / t < 1 := by have : 0 < 1 / t := by positivity
                                     linarith
      exact (quantile_le_iff μ hp0 hp1 (U μ t)).mp le_rfl
    have h1t : 1 / t < δ := by
      rw [div_lt_iff₀ ht0]
      have : 2 / δ ≤ t := le_max_right _ _
      rw [div_le_iff₀ hδ] at this; linarith
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < xs - U μ t by linarith)] with s hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [Real.dist_eq, sub_zero, abs_of_pos (hgpos' s hs0)]
    have := (cdf μ).mono (show U μ t ≤ xs - s by linarith)
    rw [hg]; simp only; unfold tailF; linarith
  -- large s: R s / s > c0
  have hbig : ∃ S : ℝ, 0 < S ∧ c0 < R S / S := by
    set s0 := |xs| + 1 with hs0
    have hs0pos : 0 < s0 := by positivity
    have hg1 : g s0 = 1 := by
      rw [hg]; simp only
      unfold tailF
      have hneg : xs - s0 < 0 := by rw [hs0]; linarith [le_abs_self xs]
      have hc : cdf μ (xs - s0) = 0 := by
        rw [cdf_eq_real]
        have : μ (Iic (xs - s0)) = 0 := measure_mono_null (Iic_subset_Iio.mpr hneg) hμ
        simp [Measure.real, this]
      rw [hc]; ring
    set S := 2 * s0 / (1 - c0) + 1 with hS
    have hS1 : 2 * s0 / (1 - c0) < S := by linarith
    have hSpos : 0 < S := by have : 0 < 2 * s0 / (1 - c0) := by
                                have : 0 < 1 - c0 := by linarith
                                positivity
                             linarith
    have hs0S : s0 ≤ S := by
      have : s0 ≤ 2 * s0 / (1 - c0) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith
      linarith
    refine ⟨S, hSpos, ?_⟩
    have h1 := (hRd s0 S hs0S).1
    have h2 := hRnn s0 hs0pos.le
    rw [hg1, mul_one] at h1
    rw [lt_div_iff₀ hSpos]
    have : 2 * s0 < (1 - c0) * S := by
      rw [div_lt_iff₀ (by linarith)] at hS1; linarith
    nlinarith
  obtain ⟨S, hSpos, hSbig⟩ := hbig
  -- existence of A n
  have hex : ∀ n : ℕ, 1 ≤ n → ∃ s, 0 < s ∧ (n : ℝ) * R s = c0 * s := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n := by linarith
    -- small s1 with g s1 < c0 / n
    obtain ⟨s1, hs1g, hs1S⟩ := ((hg0.eventually (gt_mem_nhds (show (0 : ℝ) < c0 / n by
      positivity))).and (Ioo_mem_nhdsGT hSpos : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), x ∈ Ioo 0 S)).exists
    have hs1S' : s1 < S := hs1S.2
    have hs1pos' : (0 : ℝ) < s1 := hs1S.1
    set f : ℝ → ℝ := fun s => (n : ℝ) * R s - c0 * s with hf
    have hfc : Continuous f := (continuous_const.mul hRcont).sub (continuous_const.mul continuous_id)
    have hf1 : f s1 ≤ 0 := by
      simp only [hf]
      have := hRle s1 hs1pos'.le
      have h2 : (n : ℝ) * (s1 * g s1) ≤ c0 * s1 := by
        rw [lt_div_iff₀ hnpos] at hs1g
        nlinarith
      nlinarith
    have hfS : 0 ≤ f S := by
      simp only [hf]
      rw [lt_div_iff₀ hSpos] at hSbig
      have := hRnn S hSpos.le
      nlinarith
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hs1S'.le hfc.continuousOn
      (show (0 : ℝ) ∈ Icc (f s1) (f S) from ⟨hf1, hfS⟩)
    refine ⟨x, lt_of_lt_of_le hs1pos' hx.1, ?_⟩
    simp only [hf] at hfx; linarith
  obtain ⟨A, hApos, hAeq⟩ : ∃ A : ℕ → ℝ, (∀ n, 0 < A n) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) * R (A n) = c0 * A n := by
    refine ⟨fun n => if hn : 1 ≤ n then (hex n hn).choose else 1, fun n => ?_, fun n hn => ?_⟩
    · simp only
      split_ifs with hn
      · exact (hex n hn).choose_spec.1
      · exact one_pos
    · simp only [dif_pos hn]
      exact (hex n hn).choose_spec.2
  have hψA : ∀ n : ℕ, 1 ≤ n → R (A n) / A n = c0 / n := by
    intro n hn
    have := hAeq n hn
    have hn1 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_eq_div_iff (hApos n).ne' hn1.ne']; linarith
  have hAanti : ∀ n : ℕ, 2 ≤ n → A n < A (n - 1) := by
    intro n hn
    by_contra hc; push Not at hc
    have h := hψmono _ _ (hApos _) hc
    rw [hψA n (by omega), hψA (n - 1) (by omega)] at h
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
    nlinarith
  have hA0 : Tendsto A atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => hApos n⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hψε : 0 < R ε / ε := div_pos (hRpos ε hε) hε
    obtain ⟨N, hN⟩ := exists_nat_gt (c0 / (R ε / ε))
    refine ⟨max N 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_left _ _) hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (hApos n)]
    by_contra hc; push Not at hc
    have h := hψmono _ _ hε hc
    rw [hψA n hn1] at h
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [div_lt_iff₀ hψε] at hN
    rw [le_div_iff₀ hnpos] at h
    nlinarith
  have hKs : Tendsto (fun s => R s / (s * g s)) (nhdsWithin 0 (Ioi 0)) (nhds c0) := by
    rw [hR, hg, hc0def]; exact hK
  have hKA : Tendsto (fun n => R (A n) / (A n * g (A n))) atTop (nhds c0) := hKs.comp hA0
  have hng : Tendsto (fun n : ℕ => (n : ℝ) * g (A n)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := c0)).div hKA hc0.ne'
    rw [div_self hc0.ne'] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := hAeq n hn
    have hA := hApos n
    have hgA := hgpos' (A n) hA
    have hRA := hRpos (A n) hA
    show c0 / (R (A n) / (A n * g (A n))) = n * g (A n)
    rw [div_div_eq_mul_div, div_eq_iff hRA.ne']
    linear_combination (-g (A n)) * this
  -- facts about a n = x* - U(n)
  have haU0 : Tendsto (fun n : ℕ => xs - U μ n) atTop (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := hUn.const_sub xs; rwa [sub_self] at this
    · filter_upwards [eventually_ge_atTop 2] with n hn
      exact hapos n (by have : (2 : ℝ) ≤ n := by exact_mod_cast hn
                        linarith)
  have hgaU : ∀ n : ℕ, 2 ≤ n → (n : ℝ) * g (xs - U μ n) ≤ 1 := by
    intro n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hp1 : 1 - 1 / (n : ℝ) < 1 := by have : 0 < 1 / (n : ℝ) := by positivity
                                         linarith
    have h := (quantile_le_iff μ hp0 hp1 (U μ n)).mp le_rfl
    rw [hg]; simp only [sub_sub_cancel]; unfold tailF
    have : (n : ℝ) * (1 / n) = 1 := by field_simp
    nlinarith
  have hgbig : ∀ n : ℕ, 2 ≤ n → ∀ s, xs - U μ n < s → 1 < (n : ℝ) * g s := by
    intro n hn s hs
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hp0 : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hp1 : 1 - 1 / (n : ℝ) < 1 := by have : 0 < 1 / (n : ℝ) := by positivity
                                         linarith
    have h : cdf μ (xs - s) < 1 - 1 / n := by
      by_contra hc; push Not at hc
      have := (quantile_le_iff μ hp0 hp1 (xs - s)).mpr hc
      have : U μ n ≤ xs - s := this
      linarith
    rw [hg]; simp only; unfold tailF
    have : (n : ℝ) * (1 / n) = 1 := by field_simp
    nlinarith
  have hgratio : ∀ c : ℝ, 0 < c → Tendsto (fun s => g (c * s) / g s) (nhdsWithin 0 (Ioi 0))
      (nhds (c ^ (-1 / γ))) := by
    intro c hc; rw [hg]; exact hgrv c hc
  have hexp : 0 < -1 / γ := div_pos_of_neg_of_neg (by norm_num) hγ
  -- S1
  have hS1 : Tendsto (fun n : ℕ => A n / (xs - U μ n)) atTop (nhds 1) := by
    rw [tendsto_order]
    constructor
    · intro l hl
      rcases le_or_gt l 0 with hl0 | hl0
      · filter_upwards [eventually_ge_atTop 2] with n hn
        exact lt_of_le_of_lt hl0 (div_pos (hApos n) (hapos n (by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith)))
      set q := l ^ (-1 / γ) with hq
      have hq1 : q < 1 := Real.rpow_lt_one hl0.le hl hexp
      filter_upwards [hng.eventually (lt_mem_nhds (show (1 + q) / 2 < 1 by linarith)),
        ((hgratio l hl0).comp haU0).eventually (gt_mem_nhds (show q < (1 + q) / 2 by linarith)),
        eventually_ge_atTop 2] with n h1 h2 hn
      simp only [Function.comp] at h2
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have ha := hapos n (by linarith)
      have hga := hgpos' _ ha
      rw [lt_div_iff₀ ha]
      by_contra hc; push Not at hc
      have hm := hgmono _ _ hc
      have h3 := hgaU n hn
      rw [div_lt_iff₀ hga] at h2
      have hnpos : (0 : ℝ) < n := by linarith
      have : (n : ℝ) * g (A n) ≤ n * g (l * (xs - U μ n)) := mul_le_mul_of_nonneg_left hm hnpos.le
      have : (n : ℝ) * g (l * (xs - U μ n)) ≤ (1 + q) / 2 * (n * g (xs - U μ n)) := by nlinarith
      have : (1 + q) / 2 * (n * g (xs - U μ n)) ≤ (1 + q) / 2 := by
        have : 0 ≤ (1 + q) / 2 := by
          have : 0 ≤ q := by positivity
          linarith
        nlinarith
      linarith
    · intro u hu
      set lam := (1 + u) / 2 with hlam
      have hlam1 : 1 < lam := by rw [hlam]; linarith
      have hlamu : lam < u := by rw [hlam]; linarith
      set c := u / lam with hc
      have hc1 : 1 < c := by rw [hc, lt_div_iff₀ (by linarith)]; linarith
      set q := c ^ (-1 / γ) with hq
      have hq1 : 1 < q := Real.one_lt_rpow hc1 hexp
      have hlamA : Tendsto (fun n : ℕ => lam * (xs - U μ n)) atTop (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have := (tendsto_nhdsWithin_iff.mp haU0).1.const_mul lam
          rwa [mul_zero] at this
        · filter_upwards [(tendsto_nhdsWithin_iff.mp haU0).2] with n hn
          exact mul_pos (lt_trans one_pos hlam1) hn
      filter_upwards [hng.eventually (gt_mem_nhds (show 1 < (1 + q) / 2 by linarith)),
        ((hgratio c (by linarith)).comp hlamA).eventually
          (lt_mem_nhds (show (1 + q) / 2 < q by linarith)),
        eventually_ge_atTop 2] with n h1 h2 hn
      simp only [Function.comp] at h2
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have ha := hapos n (by linarith)
      have hlampos : 0 < lam * (xs - U μ n) := mul_pos (by linarith) ha
      have hga := hgpos' _ hlampos
      rw [div_lt_iff₀ ha]
      by_contra hcon; push Not at hcon
      have hcu : c * (lam * (xs - U μ n)) = u * (xs - U μ n) := by
        rw [hc]; field_simp
      have hm := hgmono _ _ (show c * (lam * (xs - U μ n)) ≤ A n by rw [hcu]; exact hcon)
      have h3 := hgbig n hn (lam * (xs - U μ n)) (by nlinarith)
      rw [lt_div_iff₀ hga] at h2
      have hnpos : (0 : ℝ) < n := by linarith
      have : (n : ℝ) * g (c * (lam * (xs - U μ n))) ≤ n * g (A n) :=
        mul_le_mul_of_nonneg_left hm hnpos.le
      have : (1 + q) / 2 * (n * g (lam * (xs - U μ n))) < n * g (c * (lam * (xs - U μ n))) := by
        nlinarith
      have : (1 + q) / 2 < (1 + q) / 2 * (n * g (lam * (xs - U μ n))) := by
        have : 0 < (1 + q) / 2 := by linarith
        nlinarith
      linarith
  -- S2
  obtain ⟨Kf, hKf⟩ : ∃ Kf : ℕ → ℝ, Kf = fun n => R (A n) / (A n * g (A n)) := ⟨_, rfl⟩
  obtain ⟨ρf, hρf⟩ : ∃ ρf : ℕ → ℝ, ρf = fun n => g (A (n - 1)) / g (A n) := ⟨_, rfl⟩
  obtain ⟨wf, hwf⟩ : ∃ wf : ℕ → ℝ, wf = fun n : ℕ => (n : ℝ) * (A (n - 1) - A n) / A n := ⟨_, rfl⟩
  have hstep : ∀ n : ℕ, 2 ≤ n → wf n * (1 - 1 / (n : ℝ) - Kf n) ≤ Kf n ∧
      Kf n ≤ wf n * ((1 - 1 / (n : ℝ)) * ρf n - Kf n) := by
    intro n hn
    have hab := hAanti n hn
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have hA' := hAeq (n - 1) (by omega)
    have hB := hAeq n (by omega)
    rw [hcast] at hA'
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hd := hRd (A n) (A (n - 1)) hab.le
    have hlow : g (A n) * (A (n - 1) - A n) ≤ R (A (n - 1)) - R (A n) := by
      rw [mul_comm]; exact hd.1
    have hup : R (A (n - 1)) - R (A n) ≤ g (A (n - 1)) * (A (n - 1) - A n) := by
      rw [mul_comm]; exact hd.2
    have e1 : c0 * A (n - 1) = ((n : ℝ) - 1) * R (A (n - 1)) := hA'.symm
    have e2 : c0 * A n = (n : ℝ) * R (A n) := hB.symm
    obtain ⟨h1, h2⟩ := w2_alg hn2 (hApos n) hab
      (hgpos' _ (hApos n)) (hRpos _ (hApos n)) e1 e2 hlow hup
    rw [hKf, hρf, hwf]
    exact ⟨h1, h2⟩
  have hwnn : ∀ n : ℕ, 2 ≤ n → 0 ≤ wf n := by
    intro n hn
    rw [hwf]; simp only
    have := hAanti n hn
    have := hApos n
    apply div_nonneg _ this.le
    apply mul_nonneg (Nat.cast_nonneg n); linarith
  have hKn : Tendsto Kf atTop (nhds c0) := by rw [hKf]; exact hKA
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using this
  -- bound on w
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 4 / (1 - c0) := ⟨_, rfl⟩
  have h1c0 : 0 < 1 - c0 := sub_pos.mpr hc01
  have hBpos : 0 < B := hB ▸ div_pos four_pos h1c0
  have hden : ∀ᶠ n : ℕ in atTop, (1 - c0) / 4 < 1 - 1 / (n : ℝ) - Kf n := by
    have := (hinv.sub hKn)
    exact this.eventually (lt_mem_nhds (by linarith))
  have hwB : ∀ᶠ n : ℕ in atTop, wf n ≤ B := by
    filter_upwards [hden, hKn.eventually (gt_mem_nhds (show c0 < 1 by linarith)),
      eventually_ge_atTop 2] with n h1 h2 hn
    have h := (hstep n hn).1
    have hw := hwnn n hn
    rw [hB, le_div_iff₀ (by linarith)]
    have : wf n * ((1 - c0) / 4) ≤ wf n * (1 - 1 / (n : ℝ) - Kf n) :=
      mul_le_mul_of_nonneg_left h1.le hw
    nlinarith
  have hρ : Tendsto ρf atTop (nhds 1) := by
    rw [tendsto_order]; constructor
    · intro l hl
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [hρf]; simp only
      have hge := hgmono _ _ (hAanti n hn).le
      have := hgpos' _ (hApos n)
      rw [lt_div_iff₀ this]; nlinarith
    · intro u hu
      obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = ((1 + u) / 2) ^ (-γ) := ⟨_, rfl⟩
      have hc1 : 1 < c := by rw [hcdef]; exact Real.one_lt_rpow (by linarith) (by linarith)
      have hcl : c ^ (-1 / γ) = (1 + u) / 2 := by
        rw [hcdef, ← Real.rpow_mul (by linarith)]
        have : -γ * (-1 / γ) = 1 := by field_simp; exact div_self hγ.ne
        rw [this, Real.rpow_one]
      have hBn : Tendsto (fun n : ℕ => 1 + B / (n : ℝ)) atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := B)).div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add this
      filter_upwards [((hgratio c (by linarith)).comp hA0).eventually
          (gt_mem_nhds (show c ^ (-1 / γ) < u by rw [hcl]; linarith)),
        hBn.eventually (gt_mem_nhds hc1), hwB, eventually_ge_atTop 2] with n h1 h2 h3 hn
      simp only [Function.comp] at h1
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hnpos : (0 : ℝ) < n := by linarith
      have hA := hApos n
      have hgA := hgpos' _ hA
      -- A (n-1) ≤ c A n
      have hle : A (n - 1) ≤ c * A n := by
        have hw : wf n = (n : ℝ) * (A (n - 1) - A n) / A n := by rw [hwf]
        have : A (n - 1) = A n * (1 + wf n / n) := by rw [hw]; field_simp; ring
        rw [this]
        have : 1 + wf n / n ≤ 1 + B / n := by gcongr
        nlinarith
      have hm := hgmono _ _ hle
      rw [hρf]; simp only
      calc g (A (n - 1)) / g (A n) ≤ g (c * A n) / g (A n) :=
            div_le_div_of_nonneg_right hm hgA.le
        _ < u := h1
  have hc0eq : c0 / (1 - c0) = -γ := by
    rw [hc0def]; have : (1 : ℝ) - γ ≠ 0 := by linarith
    field_simp; ring
  have hlo : Tendsto (fun n => Kf n / ((1 - 1 / (n : ℝ)) * ρf n - Kf n)) atTop (nhds (-γ)) := by
    rw [← hc0eq]
    have h := (hinv.mul hρ).sub hKn
    rw [one_mul] at h
    exact hKn.div h h1c0.ne'
  have hhi : Tendsto (fun n => Kf n / (1 - 1 / (n : ℝ) - Kf n)) atTop (nhds (-γ)) := by
    rw [← hc0eq]
    exact hKn.div (hinv.sub hKn) h1c0.ne'
  have hwlim : Tendsto wf atTop (nhds (-γ)) := by
    have hden2 : ∀ᶠ n : ℕ in atTop, 0 < (1 - 1 / (n : ℝ)) * ρf n - Kf n := by
      have := (hinv.mul hρ).sub hKn
      exact this.eventually (lt_mem_nhds (by simp; linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [hden2, eventually_ge_atTop 2] with n h hn
      rw [div_le_iff₀ h]; linarith [(hstep n hn).2]
    · filter_upwards [hden, eventually_ge_atTop 2] with n h hn
      rw [le_div_iff₀ (by linarith)]; linarith [(hstep n hn).1]
  have hS2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - A (n - 1) / A n)) atTop (nhds γ) := by
    have := hwlim.neg
    rw [neg_neg] at this
    refine this.congr (fun n => ?_)
    rw [hwf]; simp only
    have := hApos n
    field_simp; ring
  -- S3
  have hRrv : ∀ c : ℝ, 0 < c → Tendsto (fun s => R (c * s) / R s) (nhdsWithin 0 (Ioi 0))
      (nhds (c ^ (1 - 1 / γ))) := by
    intro c hc
    have hcs : Tendsto (fun s : ℝ => c * s) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
      · have : Tendsto (fun s : ℝ => c * s) (nhds 0) (nhds (c * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · exact mul_pos hc hs
    have h1 := (hKs.comp hcs).div hKs hc0.ne'
    have h2 := (h1.mul_const c).mul (hgratio c hc)
    have hval : c0 / c0 * c * c ^ (-1 / γ) = c ^ (1 - 1 / γ) := by
      rw [div_self hc0.ne', one_mul, sub_eq_add_neg, Real.rpow_add hc, Real.rpow_one]
      congr 2; ring
    rw [hval] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (0 : ℝ) < s := hs
    have hcs' : 0 < c * s := mul_pos hc hs'
    simp only [Pi.div_apply, Function.comp_apply]
    have := hgpos' s hs'; have := hgpos' (c * s) hcs'
    have := hRpos s hs'; have := hRpos (c * s) hcs'
    field_simp
  have hAm1 : Tendsto (fun n : ℕ => A (n - 1)) atTop (nhdsWithin 0 (Ioi 0)) :=
    hA0.comp (tendsto_sub_atTop_nat 1)
  have hratioA : Tendsto (fun n : ℕ => A (n - 1) / A n) atTop (nhds 1) := by
    have h := hS2.mul (tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero] at h
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    field_simp; ring
  have hnn1 : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) - 1)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at h
    have h2 := h.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp
  refine ⟨A, hApos, hS1, hS2, fun y hy => ?_⟩
  have h := ((hnn1.mul hratioA).mul_const c0).mul ((hRrv y hy).comp hAm1)
  have hval : 1 * 1 * c0 * y ^ (1 - 1 / γ) = -γ / (1 - γ) * y ^ (-(1 - γ) / γ) := by
    rw [hc0def, one_mul, one_mul]
    congr 2
    rw [neg_div, sub_div, div_self hγ.ne]; ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hA' := hAeq (n - 1) (by omega)
  rw [hcast] at hA'
  have hApos' := hApos (n - 1)
  have hRpos' := hRpos _ hApos'
  have hAn := hApos n
  simp only [Function.comp]
  have hRdef : (∫ u in Ioi (xs - A (n - 1) * y), tailF μ u) = R (y * A (n - 1)) := by
    rw [hR, mul_comm]
  rw [hRdef]
  generalize R (y * A (n - 1)) = Q
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  linear_combination (-Q) * hA'
