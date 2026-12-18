-- Prove2me | solution 1 for MultiunitProphetEVT.gumbel_tail_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:34.032479+00:00
-- url     : https://prove2.me/submissions/9266f2a6-504f-4f87-a5a0-286e1f248c19

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Theorems.hex_e1.hex_03.Thm_MultiunitProphetEVT_gumbel_U_ratio
import Theorems.hex_87.hex_fc.Thm_MultiunitProphetEVT_U_eventually_pos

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

/-- `U` is monotone on `(1, ∞)`. -/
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


private lemma tailF_anti' (μ : Measure ℝ) [IsProbabilityMeasure μ] {x y : ℝ} (hxy : x ≤ y) :
    tailF μ y ≤ tailF μ x := by
  unfold tailF; linarith [(cdf μ).mono hxy]

private lemma tailF_nonneg' (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) : 0 ≤ tailF μ x := by
  unfold tailF; linarith [cdf_le_one μ x]

private lemma tailF_meas' (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (tailF μ) := by
  unfold tailF
  exact measurable_const.sub (cdf μ).mono.measurable

/-- `F̄(U(s)) ≤ 1/s` for `s > 1`. -/
private lemma tail_at_U' (μ : Measure ℝ) [IsProbabilityMeasure μ] {s : ℝ} (hs : 1 < s) :
    tailF μ (U μ s) ≤ 1 / s := by
  have hs0 : 0 < s := by linarith
  have hp0 : 0 < 1 - 1 / s := by rw [sub_pos, div_lt_one hs0]; exact hs
  have hp1 : 1 - 1 / s < 1 := by have : 0 < 1 / s := by positivity
                                 linarith
  have := (quantile_le_iff μ hp0 hp1 (U μ s)).mp le_rfl
  unfold tailF; linarith

/-- On an interval `[x, ∞)` where `F̄` vanishes beyond `M`, or anywhere bounded, integrability glues. -/
private lemma integrableOn_glue (μ : Measure ℝ) [IsProbabilityMeasure μ] {x M : ℝ} (hxM : x ≤ M)
    (h : IntegrableOn (tailF μ) (Ioi M)) : IntegrableOn (tailF μ) (Ioi x) := by
  rw [← Ioc_union_Ioi_eq_Ioi hxM]
  refine IntegrableOn.union ?_ h
  refine Measure.integrableOn_of_bounded (M := 1) ?_ (tailF_meas' μ).aestronglyMeasurable ?_
  · rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  · refine Eventually.of_forall (fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (tailF_nonneg' μ t)]
    unfold tailF; linarith [cdf_nonneg μ t]

/-- Dyadic decay `F̄(2y) ≤ F̄(y)/8` beyond `y0` gives `F̄(y) ≤ 4 F̄(x) (x/y)²` for `y ≥ x ≥ y0`. -/
private lemma tail_power_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {y0 : ℝ} (hy0 : 0 < y0)
    (hdec : ∀ y, y0 ≤ y → tailF μ (2 * y) ≤ tailF μ y / 8) {x : ℝ} (hx : y0 ≤ x) :
    ∀ y, x ≤ y → tailF μ y ≤ 4 * tailF μ x * (x / y) ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hx
  have hFx := tailF_nonneg' μ x
  have key : ∀ m : ℕ, ∀ y, x ≤ y → y ≤ 2 ^ m * x → tailF μ y ≤ 4 * tailF μ x * (x / y) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro y hxy hy
      simp only [pow_zero, one_mul] at hy
      have : y = x := le_antisymm hy hxy
      subst this
      rw [div_self hx0.ne']; linarith
    | succ m ih =>
      intro y hxy hy
      have hy0' : 0 < y := lt_of_lt_of_le hx0 hxy
      by_cases h2 : y ≤ 2 * x
      · have h1 := tailF_anti' μ hxy
        have hr : 1 / 4 ≤ (x / y) ^ 2 := by
          have : 1 / 2 ≤ x / y := by rw [le_div_iff₀ hy0']; linarith
          nlinarith
        nlinarith
      · push Not at h2
        have hhalf : x ≤ y / 2 := by linarith
        have hhalf' : y / 2 ≤ 2 ^ m * x := by rw [pow_succ] at hy; linarith
        have h1 := ih (y / 2) hhalf hhalf'
        have h2' := hdec (y / 2) (by linarith)
        rw [show 2 * (y / 2) = y by ring] at h2'
        have e : (x / (y / 2)) ^ 2 = 4 * (x / y) ^ 2 := by field_simp; ring
        rw [e] at h1
        have : 0 ≤ tailF μ x * (x / y) ^ 2 := by positivity
        nlinarith
  intro y hxy
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (y / x) (by norm_num : (1 : ℝ) < 2)
  exact key m y hxy (by rw [div_lt_iff₀ hx0] at hm; linarith)

/-- Integrability and the Karamata-type bound `∫_x^∞ F̄ ≤ 4 x F̄(x)` beyond `y0`. -/
private lemma tail_int_bound (μ : Measure ℝ) [IsProbabilityMeasure μ] {y0 : ℝ} (hy0 : 0 < y0)
    (hdec : ∀ y, y0 ≤ y → tailF μ (2 * y) ≤ tailF μ y / 8) {x : ℝ} (hx : y0 ≤ x) :
    IntegrableOn (tailF μ) (Ioi x) ∧ (∫ u in Ioi x, tailF μ u) ≤ 4 * x * tailF μ x := by
  have hx0 : 0 < x := lt_of_lt_of_le hy0 hx
  have hpb := tail_power_bound μ hy0 hdec hx
  set g : ℝ → ℝ := fun y => 4 * tailF μ x * x ^ 2 * y ^ (-2 : ℝ) with hg
  have hgi : IntegrableOn g (Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx0).const_mul _
  have hle : ∀ y ∈ Ioi x, tailF μ y ≤ g y := by
    intro y hy
    have hy0' : 0 < y := lt_trans hx0 hy
    have := hpb y (le_of_lt hy)
    simp only [hg]
    rw [Real.rpow_neg hy0'.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [div_pow] at this
    calc tailF μ y ≤ 4 * tailF μ x * (x ^ 2 / y ^ 2) := this
      _ = 4 * tailF μ x * x ^ 2 * (y ^ 2)⁻¹ := by ring
  have hint : IntegrableOn (tailF μ) (Ioi x) := by
    refine Integrable.mono' hgi (tailF_meas' μ).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall (fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (tailF_nonneg' μ y)]
    exact hle y hy
  refine ⟨hint, ?_⟩
  have h1 : (∫ u in Ioi x, tailF μ u) ≤ ∫ u in Ioi x, g u :=
    setIntegral_mono_on hint hgi measurableSet_Ioi hle
  have h2 : (∫ u in Ioi x, g u) = 4 * x * tailF μ x := by
    simp only [hg]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hx0]
    have : (-2 : ℝ) + 1 = -1 := by norm_num
    rw [this, Real.rpow_neg_one]
    field_simp
  linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF 0)) :
    (∀ x : ℝ, IntegrableOn (tailF μ) (Ioi x)) ∧
      ∀ c : ℝ, 1 < c → Tendsto (fun n : ℕ => (n : ℝ) * (∫ u in Ioi (c * U μ n), tailF μ u) /
        U μ n) atTop (nhds 0) := by
  have hratio := gumbel_U_ratio μ hμ hD
  have hposN := U_eventually_pos μ hμ 0 hD
  set W : ℕ → ℝ := fun n => U μ ((n : ℝ) + 2) with hW
  have hWmono : Monotone W := by
    intro a b hab
    simp only [hW]
    exact U_mono μ (by have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
                       linarith) (by exact_mod_cast (by omega : a + 2 ≤ b + 2))
  have hWU : ∀ n : ℕ, 2 ≤ n → U μ n = W (n - 2) := by
    intro n hn
    simp only [hW]
    congr 1
    rw [Nat.cast_sub hn]; push_cast; ring
  by_cases hB : BddAbove (range W)
  · -- finite end-point
    set L := ⨆ n, W n with hL
    have hWL : Tendsto W atTop (nhds L) := tendsto_atTop_ciSup hWmono hB
    have hUL : Tendsto (fun n : ℕ => U μ n) atTop (nhds L) := by
      have := hWL.comp (tendsto_sub_atTop_nat 2)
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      simp only [Function.comp]; rw [hWU n hn]
    have hzero : ∀ y, L < y → tailF μ y = 0 := by
      intro y hy
      have hcdf : ∀ n : ℕ, 2 ≤ n → 1 - 1 / (n : ℝ) ≤ cdf μ y := by
        intro n hn
        have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hp0 : 0 < 1 - 1 / (n : ℝ) := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith
        have hp1 : 1 - 1 / (n : ℝ) < 1 := by
          have : 0 < 1 / (n : ℝ) := by positivity
          linarith
        have hle : U μ n ≤ y := by
          rw [hWU n hn]; exact le_trans (le_ciSup hB _) hy.le
        exact (quantile_le_iff μ hp0 hp1 y).mp hle
      have hlim : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
        simpa using this
      have hev2 : ∀ᶠ n : ℕ in atTop, 1 - 1 / (n : ℝ) ≤ cdf μ y := by
        filter_upwards [eventually_ge_atTop 2] with n hn
        exact hcdf n hn
      have h1 : 1 ≤ cdf μ y := le_of_tendsto hlim hev2
      unfold tailF; linarith [cdf_le_one μ y]
    have hLpos : 0 < L := by
      obtain ⟨N, hN⟩ := eventually_atTop.mp hposN
      have h1 := hN (N + 2) (by omega)
      rw [hWU (N + 2) (by omega)] at h1
      exact lt_of_lt_of_le h1 (le_ciSup hB _)
    refine ⟨fun x => ?_, fun c hc => ?_⟩
    · refine integrableOn_glue μ (le_max_left x (L + 1)) ?_
      have : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi (max x (L + 1))) := integrableOn_zero
      refine this.congr_fun (fun y hy => ?_) measurableSet_Ioi
      have : L < y := by
        have := lt_of_le_of_lt (le_max_right x (L + 1)) hy
        linarith
      rw [hzero y this]
    · have hcL : L < c * L := by nlinarith
      have hev : ∀ᶠ n : ℕ in atTop, L < c * U μ n :=
        (hUL.const_mul c).eventually (lt_mem_nhds hcL)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      have h0 : (∫ u in Ioi (c * U μ n), tailF μ u) = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero (fun y hy => hzero y (lt_trans hn hy))
      rw [h0]; simp
  · -- infinite end-point
    have hWinf : Tendsto W atTop atTop := tendsto_atTop_atTop_of_monotone' hWmono hB
    have hUinf : Tendsto (fun n : ℕ => U μ n) atTop atTop := by
      have := hWinf.comp (tendsto_sub_atTop_nat 2)
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      simp only [Function.comp]; rw [hWU n hn]
    -- positivity of U for large real t
    obtain ⟨N, hN⟩ := eventually_atTop.mp hposN
    have hUposR : ∀ t : ℝ, (N : ℝ) + 2 ≤ t → 0 < U μ t := by
      intro t ht
      have h1 := hN (N + 2) (by omega)
      push_cast at h1
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      exact lt_of_lt_of_le h1 (U_mono μ (by linarith) ht)
    -- U(8t) < 2 U(t) eventually
    obtain ⟨t0, ht0⟩ := eventually_atTop.mp ((hratio 8 (by norm_num)).eventually
      (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num)))
    set T0 := max (max t0 ((N : ℝ) + 2)) 2 with hT0
    have hU8 : ∀ t, T0 ≤ t → U μ (8 * t) < 2 * U μ t := by
      intro t ht
      have h1 := ht0 t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
      have h2 := hUposR t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
      rwa [div_lt_iff₀ h2] at h1
    -- dyadic decay of the tail
    have hFlim : Tendsto (tailF μ) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ)
      rw [sub_self] at this
      exact this
    have hT02 : (2 : ℝ) ≤ T0 := le_max_right _ _
    have hT0inv : (0 : ℝ) < 1 / T0 := by positivity
    obtain ⟨y1, hy1⟩ := eventually_atTop.mp ((hFlim.eventually (gt_mem_nhds hT0inv)).and
      ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))))
    set y0 := max y1 1 with hy0
    have hy0pos : 0 < y0 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hFpos : ∀ x, 0 < tailF μ x := by
      intro x
      have hnb : ¬ BddAbove (range W) := hB
      rw [not_bddAbove_iff] at hnb
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hnb x
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hn2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hp0 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by linarith)]; linarith
      have hp1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      have : ¬ (1 - 1 / ((n : ℝ) + 2) ≤ cdf μ x) := by
        rw [← quantile_le_iff μ hp0 hp1 x]
        push Not
        exact hn
      push Not at this
      unfold tailF; linarith
    have hdec : ∀ y, y0 ≤ y → tailF μ (2 * y) ≤ tailF μ y / 8 := by
      intro y hy
      obtain ⟨hFy, hcy⟩ := hy1 y (le_trans (le_max_left _ _) hy)
      have hF := hFpos y
      set t := 1 / tailF μ y with ht
      have hT0pos : (2 : ℝ) ≤ T0 := le_max_right _ _
      have htT : T0 ≤ t := by
        rw [ht, le_div_iff₀ hF]
        rw [lt_div_iff₀ (by linarith)] at hFy
        linarith
      have ht1 : 1 < t := by linarith
      -- U(t) ≤ y
      have hUt : U μ t ≤ y := by
        unfold U
        have : 1 - 1 / t = cdf μ y := by rw [ht, one_div_one_div]; unfold tailF; ring
        rw [this]
        have hp1 : cdf μ y < 1 := by unfold tailF at hF; linarith
        exact (quantile_le_iff μ hcy hp1 y).mpr le_rfl
      have h8 := hU8 t htT
      have hle : U μ (8 * t) ≤ 2 * y := by linarith
      have h1 := tailF_anti' μ hle
      have h2 := tail_at_U' μ (show 1 < 8 * t by linarith)
      have : 1 / (8 * t) = tailF μ y / 8 := by rw [ht]; field_simp
      linarith
    have hint_big : ∀ x, y0 ≤ x → IntegrableOn (tailF μ) (Ioi x) ∧
        (∫ u in Ioi x, tailF μ u) ≤ 4 * x * tailF μ x :=
      fun x hx => tail_int_bound μ hy0pos hdec hx
    refine ⟨fun x => integrableOn_glue μ (le_max_left x y0) (hint_big _ (le_max_right _ _)).1,
      fun c hc => ?_⟩
    have hc0 : 0 < c := by linarith
    -- n F̄(c U(n)) → 0
    have hnF : Tendsto (fun n : ℕ => (n : ℝ) * tailF μ (c * U μ n)) atTop (nhds 0) := by
      rw [tendsto_order]
      refine ⟨fun l hl => Eventually.of_forall (fun n =>
        lt_of_lt_of_le hl (mul_nonneg (Nat.cast_nonneg _) (tailF_nonneg' μ _))), fun ε hε => ?_⟩
      set K := 2 / ε + 2 with hK
      have hK1 : 1 < K := by rw [hK]; have := div_pos two_pos hε; linarith
      have hKpos : 0 < K := by linarith
      have hr := (hratio K hKpos).comp tendsto_natCast_atTop_atTop
      filter_upwards [hr.eventually (gt_mem_nhds hc), hUinf.eventually (eventually_gt_atTop 0),
        eventually_ge_atTop 1] with n hn hUn hn1
      simp only [Function.comp] at hn
      rw [div_lt_iff₀ hUn] at hn
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have h1 := tailF_anti' μ hn.le
      have h2 := tail_at_U' μ (show 1 < K * n by nlinarith)
      have h3 : (n : ℝ) * tailF μ (c * U μ n) ≤ 1 / K := by
        calc (n : ℝ) * tailF μ (c * U μ n) ≤ n * (1 / (K * n)) :=
              mul_le_mul_of_nonneg_left (le_trans h1 h2) (Nat.cast_nonneg _)
          _ = 1 / K := by field_simp
      have h4 : 1 / K < ε := by
        rw [div_lt_iff₀ hKpos, hK]
        have : ε * (2 / ε) = 2 := by field_simp
        nlinarith
      linarith
    have hup := (hnF.const_mul (4 * c))
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hUinf.eventually (eventually_gt_atTop 0)] with n hn
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (setIntegral_nonneg measurableSet_Ioi (fun u _ => tailF_nonneg' μ u))) hn.le
    · filter_upwards [hUinf.eventually (eventually_gt_atTop 0),
        (hUinf.const_mul_atTop hc0).eventually (eventually_ge_atTop y0)] with n hn hcn
      have hb := (hint_big _ hcn).2
      rw [div_le_iff₀ hn]
      have : (n : ℝ) * (∫ u in Ioi (c * U μ n), tailF μ u) ≤
          n * (4 * (c * U μ n) * tailF μ (c * U μ n)) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      nlinarith
